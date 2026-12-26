import sys, os; sys.path.insert(0, os.path.dirname(__file__))
from name_check import problems
def test_ok(): assert problems('LeanLab/Foo/Bar_1.lean') == []
def test_reserved(): assert problems('a/NUL.txt') and problems('com1') and problems('x/Lpt9.log')
def test_trailing(): assert problems('a/b.') and problems('a/b ')
def test_chars(): assert all(problems(f'a/x{c}y') for c in ':?*\\<>"|')
def test_len(): assert problems('a/' + 'b' * 240)
def test_nonascii(): assert problems('a/PROGRESS-\u5415 Air.md') and problems('LeanLab/C\uf03aUsers')
