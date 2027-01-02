(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflFastModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflSlowModel () := KReplay.lz_vm "#$7yC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ub!s+#agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_!sD39Datatypes3fst!t]l<DeflateState>ds_prev_lengthK!tP+7Numbers7BinNums8positive01!sK=1Z02C56Stdlib6ZArith6BinInt1Z3sub!t-G!sh=2ltI!v_73and00c!v?k=!v?#SlowM!s4#;stally_core!t1z<!t1'hainI!xs;6option00K!xxx=d!s3%_s!s4#01!wL<6modulo!|,s5wrap8!yT=add!tAs6!tA#32!s}x16!v_=shiftr!ua=divK!{N72eq!w^>9mod_smallC!zepFast!ze%!wh$_mod256K!ze;4list01I!sFA0K4!u=&9micromega6VarMap1t02I!sD?0!sD6=RingM!s4'7Formula!t587Env!sT#5PExpr02!sIE1C!sI55Tauto8B!t8&!sH6:Z!t^+=Z!sT$CheckerI!xJ;0C!um<4find!t3AC!t30_sou!sX#!t966!#9f$!y<zI!{d%_!s,-32_pre!t?{:!zU%idem!t0zE!}g%8!uJ1!t;zC!uE%!t91!#;X<e!#4lr7arr_set!s~xget!|}E3K!~>L1K!}P<G!sJ'4!#@>?1I!#<<~!#<<&0I!tR?0!ugD3Op2!#45=5eKind!#6q<uni!#6q8!se%4kind!#C^-!sf81!#CCF3!tS=bool00!yml4Prog3blk!x/y5cstrm!t~n!y51!#H=$_code_a!t2y6d!t,$I!#9'?;!#3W$!tC$!y8#!x'@1!twy;ds_sym_nex!#LTy<set!#$1~!#M_&ending_buf!t3}lit!t/#size!wU~trstar!vJz=!#Q'&match!t2y?!xa#!#'W~!t4$7tree_fc!t+y4Freq!xSz!v=#!#%3~e:!~4&e!#E@m!~31!{s#ookahea!t1zBds!zb%_available!~7}block_!},~?!uD+!#[32!#YB21K!|<~i!#$-~!t-%2!#ZGyB!#ZG-_keeps!t8z?!t80eq!t5z6sistep!#W1<eqb!#bt;4negb!zil:!x8&BlkC!#Gc'low_insert!#E-;3nat00!u8=ltb!#Ej<prod!#Cjm9!u:&Lz;fill_window!v_=andbK!v_v8loop_out03!#CY;!#b,&1!sHD2!v>v=!xD%_string!#>A~!#iS+!#7a|!#6T$!#7a}>!uA+!#Ai}@!t3#!#8o-!t5yA!vO$x_lazy!#%E~9ds_w_!#GN#!~{=eb!{Cwlongest!#%T~!#Ht%ategy!#s><or!uVm5T!s<#=tr_!#:9$di!#tCz=!zG#!#Ca+!#jf;to_na!tRzC!{s,!#D&~!#QS'!#N/r!#8\,;flush!#E6$!|y~!#;2$!z+q<!z++lit!}`v@!v9-_only!v>y7!}c%m!yWzcs!zb%_ou!yWxA!#Bn/body!#Eey7!t/$p!#bh=!#C7#!#f2l!#Aj7!#a&y9MIN_MATCH!t-y3NIL!#D{~t!#Num!t,82!#9Dy!w>#LOOKAHEAD!t2l!#o=%:Z_NO_FLUSHK!#4Nt;!#Uk'!$&q#!u2uFILTERED!#5NyTOO_FARI!#&8~te!}hn!#5L;!zd#".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition stally_core (s : deflate_state) : deflate_state * bool :=
  tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s)) (ds_prev_length s - MIN_MATCH).

(* [comment removed for export] *)
Definition stally_chain (s : deflate_state) : deflate_state :=
  let n := ds_sym_next s in
  let d := (ds_strstart s - 1 - ds_prev_match s) mod 65536 in
  let len := ds_prev_length s - 3 in
  let lc := arr_get length_code_a len in
  let dc := d_code ((ds_strstart s - 1 - ds_prev_match s - 1) mod 65536) in
  let s6 := sym_buf_set (set_sym_next (sym_buf_set (set_sym_next (sym_buf_set (set_sym_next s (n + 1)) n d) (n + 2)) (n + 1) (d / 256)) (n + 3)) (n + 2) len in
  let s7 := set_Freq s6 TL (lc + 257) (Freq s6 TL (lc + 257) + 1) in
  set_Freq s7 TD dc (Freq s7 TD dc + 1).

Lemma stally_chain_eq : forall s, 0 <= ds_prev_length s - 3 < 256 -> fst (stally_core s) = stally_chain s.
Proof.
(*                                                   the replayed term with one more binder in each of its 1 match(es) on DeflateState.deflate_state (the 1.4 slid field) *)
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p'0p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrS  p4p70S !p/C47Corelib4Init5Logic8eq_ind_rS #p4p710p8Q !p/C47Corelib4Init9Datatypes3fstS !p4p710p8p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00S $p/I47Corelib4Init5Logic3and00S %p/C56Stdlib6ZArith6BinInt1Z2leS &p/K47Corelib7Numbers7BinNums1Z01S 'p/C56Stdlib6ZArith6BinInt1Z3subS (p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState>ds_prev_lengthS )f0O1p/K47Corelib7Numbers7BinNums1Z02S *p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1S +O1O2S ,O2p/C56Stdlib6ZArith6BinInt1Z2ltS -Q ,Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1S ,O1O2O2Q $Q %Q &Q 'Q (Q )f0O1Q *Q +O1O2S .O2Q -Q .Q *Q ,O1O2O2p/I47Corelib4Init5Logic2eq00S .Q $Q !Q $p/I47Corelib4Init9Datatypes4bool00S /p/c:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflSlowModel;stally_coreS 0f1O1O3p/c:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflSlowModel<stally_chainS 1f1O1O3h03Hml]0f1p/I47Corelib7Numbers7BinNums1Z00S 2Q  Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q  Q 2Q  Q  Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q  Q  Q  Q  Q  Q  Q 2Q 2Q 2Q  Q  Q 2Q 2Q  Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2Q 2p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel4Prog3blkS 3p/I47Corelib4Init9Datatypes6option00S 4Q 3O1Q 4Q 3O1Q 4Q 3O1Q 4Q 3O1p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00Q %Q &Q 'Q (Q )p/K:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state01S )fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsO1Q *Q +O1O2S 3O2Q -Q 3Q *Q ,O1O2O2p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=length_code_aQ  p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState6d_codeQ 2Q 2h04dist]0Q #Q 2p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface5wrap8S  p/C56Stdlib6ZArith6BinInt1Z6moduloS 3Q (Q (fZQ *p/K47Corelib7Numbers7BinNums8positive03S 4O1S 5O2f\O2S 6Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 7O1S 8O2S 9O1Q 2Q .Q $Q )fup/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface7arr_setS :Q 2Q :Q 2Q :Q 2ftp/C56Stdlib6ZArith6BinInt1Z3addS ;fCfBO2S <f0O4Q ;fCQ ;fBQ *Q 4O1S =O2S >O2S ?Q  p/C56Stdlib6ZArith6BinInt1Z6shiftrS @p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface6wrap16S Ap/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface6wrap32S BQ (Q (f[Q =O2f]O2S CO1O1S DQ *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1S EO1O2O1O4Q ;fCQ ;Q >Q =O2S >O2S FQ  Q  Q (fXQ *Q +O1S GO2S HO1S IO1S JO4fsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRQ :Q 2fQQ ;Q ;p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface7arr_getS KQ 2f2Q IO3S LQ *Q ,O1S MO2Q =O2S NQ AQ ;Q KQ 2fQQ NO3Q =O2O1O4S NfPQ :Q 2fOf1Q AQ (Q DQ =O2O1O1S DQ AQ ;Q KQ 2fOQ DO3Q =O2O1O4S DfNfMfLfKfJfIfHfGfFfEfDfCQ ;Q >Q =O2S >fAf@f?f>f=f<f;f:f9f8f7f6f5f4fvOsQ )fuQ :Q 2Q :Q 2Q :Q 2ftQ <Q  Q 3Q CQ *Q 7O1S <O2S OO1O4S PQ ?Q  p/C56Stdlib6ZArith6BinInt1Z3divS QQ OQ MO2O1O4S OQ ;fCQ ;fBQ *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S RO1O2O2Q IO4fsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRQ :Q 2fQQ ;Q KQ 2f2Q HO3S SQ *p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1S TO1O2S UQ AQ ;Q KQ 2fQQ UO3Q =O2O1O4fPQ :Q 2fOf1Q 3Q (Q CQ =O2Q <O2O1S <Q AQ ;Q KQ 2fOQ <O3Q =O2O1O4fNfMfLfKfJfIfHfGfFfEfDfCQ ;fBQ GO2fAf@f?f>f=f<f;f:f9f8f7f6f5f4fvOsS GO3h01zW0Q #Q 2Q QQ 9Q *Q ,O1S 9O2Q 2Q .Q $Q )fuQ :Q 2Q :Q 2Q PQ ?Q  f0O1O4Q FQ JO4fsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRQ NfPQ DfNfMfLfKfJfIfHfGfFfEfDfCQ >fAf@f?f>f=f<f;f:f9f8f7f6f5f4fvOsQ GO3h01zW0Q #Q 2Q  Q (fWQ *Q +O1O2S JO1S ?Q 2Q .Q $Q )fuQ :Q 2Q OQ Ff0O4fsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRQ NfPQ DfNfMfLfKfJfIfHfGfFfEfDfCQ >fAf@f?f>f=f<f;f:f9f8f7f6f5f4fvOsQ GO3h01zW0Q #Q 2Q 3Q (Q 6Q 5O2Q 8O2Q 2Q .Q $Q )fuQ :Q 2Q OQ FQ IO4fsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRQ NfPQ :Q 2fOf1f0O1S NQ AQ ;Q KQ 2fOQ NO3Q =O2O1O4fNfMfLfKfJfIfHfGfFfEfDfCQ >fAf@f?f>f=f<f;f:f9f8f7f6f5f4fvOsQ GO3h01zW0Q #Q 2Q 3Q JQ 9O2S GQ 2Q .Q 2Q SQ KQ 2f2f0O3O3h01zW0S >Q #Q 2Q JQ >p/K47Corelib4Init5Logic2eq01S >Q 2Q KQ 2f1Q JO3S #O2Q Gp/C56Stdlib6ZArith6BinInt1Z9mod_smallQ JQ 9f2O3O6Q ?p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflFastModel<wrap8_mod256Q JO1O6Q .Q 2Q #Q KQ 2f1Q ?O3O3p/C47Corelib4Init5Logic6eq_indS #Q 2Q SQ 2Q .Q $Q )fvQ :Q 2Q :Q 2Q :Q 2fuQ ;fDfCO2Q  Q 3Q (Q (f\Q *Q 4O1S 9O2f^O2S GQ *Q 7O1S NO2S IO1O4Q ;fDQ ;fCQ 9O2S FO2Q  Q QQ IQ *Q ,O1S IO2O1O4S OQ ;fDQ ;Q FQ 9O2S FO2Q  Q (fYQ *Q +O1S 8O2S DO1S PO4ftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSQ :Q 2fRQ ;Q ;f0Q IO2Q 9O2S <Q AQ ;Q KQ 2fRQ <O3Q 9O2O1O4fQQ :Q 2fPf2Q 3Q (Q GQ 9O2Q NO2O1S NQ AQ ;Q KQ 2fPQ NO3Q 9O2O1O4S NfOfNfMfLfKfJfIfHfGfFfEfDQ ;Q FQ 9O2S FfBfAf@f?f>f=f<f;f:f9f8f7f6f5fwOsQ )fvQ :Q 2Q OQ ;fDQ ;fCQ *Q RO1O2O2Q PO4ftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSQ :Q 2fRQ ;Q KQ 2f3Q DO3S PQ *Q TO1O2S OQ AQ ;Q KQ 2fRQ OO3Q 9O2O1O4fQQ NfOfNfMfLfKfJfIfHfGfFfEfDQ ;fCQ 8O2S 8fBfAf@f?f>f=f<f;f:f9f8f7f6f5fwOsO3h01zW0Q %Q &Q 'Q HO2Q -Q HQ MO2Q .Q 2Q OQ ;Q ;Q PQ IO2Q 9O2S 9O3f3Q &Q 'Q (fZQ *Q +O1S PO2S HO2S NQ -Q (f[Q *Q +O1S GO2S <Q *Q ,O1S CO2f5f>O1Q 2Q 2p/K47Corelib4Init9Datatypes4list01S Vp/I46Stdlib9micromega:ZMicromega;ZArithProof00S WO1p/I47Corelib4Init9Datatypes4list00S XQ WO1p/K46Stdlib9micromega6VarMap1t02S YQ 2f1O2p/I46Stdlib9micromega6VarMap1t00S ZQ 2O1p/K46Stdlib9micromega5Tauto8GFormula04S [p/I46Stdlib9micromega=RingMicromega7Formula00S ]Q 2O1S ^p/C46Stdlib9micromega5Tauto5eKindS _p/I47Corelib4Init9Datatypes4unit00S `Q `p/K46Stdlib9micromega5Tauto4kind01S ap/K46Stdlib9micromega=RingMicromega7Formula01S bQ 2p/K46Stdlib9micromega7EnvRing5PExpr03S cQ 2p/K46Stdlib9micromega7EnvRing5PExpr02S dQ 2Q 4O2S ep/K46Stdlib9micromega7EnvRing5PExpr01S fQ 2Q *Q TO1O2O3p/K46Stdlib9micromega=RingMicromega3Op201S gQ cQ 2Q cQ 2Q eQ fQ 2Q *Q ,O1O2O3Q fQ 2Q *Q 4O1S eO2O3O4p/K47Corelib4Init9Datatypes4unit01S hO7p/C46Stdlib9micromega5Tauto8BFormulaS iQ ^Q aO2p/C46Stdlib9micromega:ZMicromegaCZTautoChecker_soundS ^f0f2Q >Q /p/K47Corelib4Init9Datatypes4bool01S jO2Q .Q /p/C46Stdlib9micromega:ZMicromega=ZTautoCheckerS kf0f2O2Q jO3dp/C46Stdlib9micromega6VarMap4findS lQ 2Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q 2Q .Q 2Q ;f0Q *Q TO1O2Q ;Q ;f0Q *Q ,O1O2Q *Q 4O1O2O3h04__x1]0f0Q KQ 2f8Q (f^Q *Q +O1O2O3O1h07__arithb0h02DCb0h02H0W0h01HW0f1f0O2n2001000000120000000Q .Q 2Q UQ ;Q ;Q SQ MO2Q =O2O3Q #Q 2Q OQ 2Q .Q $Q )fwQ :Q 2Q :Q 2Q :Q 2fvQ ;fEfDO2Q  Q 3Q (Q (f]Q *Q 4O1S OO2f_O2S =Q *Q 7O1S MO2S SO1O4Q ;fEQ ;fDQ OO2S UO2Q  Q QQ SQ *Q ,O1S SO2O1O4S mQ ;fEQ ;Q UQ OO2S UO2Q  Q HO1S nO4fuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTQ :Q 2fSf0Q AQ ;Q KQ 2fSf0O3Q OO2O1O4fRQ :Q 2fQf3Q 3Q (Q =Q OO2Q MO2O1S MQ AQ ;Q KQ 2fQQ MO3Q OO2O1O4S MfPfOfNfMfLfKfJfIfHfGfFfEQ ;Q UQ OO2S =fCfBfAf@f?f>f=f<f;f:f9f8f7f6fxOsQ )fwQ :Q 2Q mQ ;fEQ ;fDQ *Q RO1O2S mO2Q nO4fuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTQ :Q 2fSQ ;Q KQ 2f4Q HO3Q *Q TO1O2S nQ AQ ;Q KQ 2fSQ nO3Q OO2O1O4fRQ MfPfOfNfMfLfKfJfIfHfGfFfEQ ;fDQ PO2S PfCfBfAf@f?f>f=f<f;f:f9f8f7f6fxOsO3h01zW0Q %Q &Q 'Q DO2Q -Q DQ IO2Q .Q 2Q PQ =O3f4Q &Q 'Q <O2Q -Q (f\Q *Q +O1S IO2S DQ *Q ,O1S MO2f6f?O1Q 2Q 2Q VQ WO1Q XQ WO1Q YQ 2f1O2Q ZQ 2O1Q [Q ]Q 2O1S OQ _Q `Q `Q aQ bQ 2Q cQ 2Q dQ 2Q 4O2S nQ fQ 2Q *Q +O1O2O3Q gQ cQ 2Q cQ 2Q cQ 2Q nQ fQ 2Q *Q 4O1O2S nO3Q nO3Q nO3O4Q hO7Q iQ OQ aO2Q ^f0f2Q >Q /Q jO2Q .Q /Q kf0f2O2Q jO3dQ lQ 2Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q 2Q .Q 2Q ;f0Q *Q +O1O2Q ;Q ;Q ;f0Q *Q 4O1S OO2Q OO2Q OO2O3h04__x1]0f0fIO1h07__arithb0h02DCb0h02H0W0h01HW0f1f0O2n2001000000120000000Q .Q 2Q 8Q FO3Q #Q 2Q PQ 2Q .Q $Q )fxQ :Q 2Q :Q 2Q :Q 2fwQ ;fFfEO2Q  Q 3Q (Q (f^Q *Q 4O1S PO2f`O2S FQ *Q 7O1S 8O2S OO1O4Q ;fFQ ;fEQ PO2S nO2Q  Q QQ OQ CO2O1O4S CQ ;fFQ ;Q nQ PO2S nO2Q  Q <O1S OO4fvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUQ :Q 2fTQ ;Q KQ 2f5Q <O3Q *Q TO1O2S <Q AQ ;Q KQ 2fTQ <O3Q PO2O1O4S <fSQ :Q 2fRf4Q 3Q (Q FQ PO2Q 8O2O1S 8Q AQ ;Q KQ 2fRQ 8O3Q PO2O1O4S PfQfPfOfNfMfLfKfJfIfHfGfFf0fDfCfBfAf@f?f>f=f<f;f:f9f8f7fyOsQ )fxQ :Q 2Q CQ ;fFQ ;fEQ *Q RO1O2S CO2Q OO4fvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUQ <fSQ PfQfPfOfNfMfLfKfJfIfHfGfFQ ;fEQ GO2fDfCfBfAf@f?f>f=f<f;f:f9f8f7fyOsS GO3h01zW0Q %Q NQ -Q HQ SO2Q .Q 2Q CQ nO3f5Q &Q 'Q DO2Q -Q (f]Q *Q +O1O2Q *Q ,O1O2f7f@O1Q 2Q 2Q VQ WO1Q XQ WO1Q YQ 2f1O2Q ZQ 2O1Q [Q ]Q 2O1S ]Q _Q `Q `Q aQ bQ 2Q cQ 2Q dQ 2Q 4O2S dQ fQ 2Q *Q RO1O2O3Q gQ cQ 2Q cQ 2Q dQ fQ 2Q *Q 4O1O2S fO3Q fO3O4Q hO7Q iQ ]Q aO2Q ^f0f2Q >Q /Q jO2Q .Q /Q kf0f2O2Q jO3dQ lQ 2Q 'f1O3O4h04__ffb0h08__varmapb0h05__witb0h04__x1W0Q 2Q .Q 2Q ;f0Q *Q RO1O2Q ;Q ;f0Q eO2Q eO2O3h04__x1]0f0fJO1h07__arithb0h02DCb0h02H0W0h01HW0f1f0O2n2001000000120000000Q .Q 2Q mQ UO3Q #Q 2Q CQ 2Q .Q $Q )fyQ :Q 2Q :Q 2Q :Q 2fxQ ;fGfFO2Q  Q 3Q (Q (f_Q *Q 4O1S 4O2faO2S CQ *Q 7O1S 7O2S #O1O4Q ;fGQ ;fFQ 4O2O2Q  Q QQ #Q MO2O1O4S MQ ;fGf0O2Q  Q DO1S #O4fwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVQ :Q 2fUQ ;Q KQ 2f6Q DO3Q *Q TO1O2S TQ AQ ;Q KQ 2fUQ TO3Q 4O2O1O4S TfTQ :Q 2fSf5Q 3Q (Q CQ 4O2Q 7O2O1S 7Q AQ ;Q KQ 2fSQ 7O3Q 4O2O1O4S 4fRfQfPfOfNfMfLfKfJfIfHfGQ ;fFQ IO2S IfEfDfCfBfAf@f?f>f=f<f;f:f9f8fzOsQ )fyQ :Q 2Q MQ ;fGQ ;fFQ *Q RO1O2O2Q #O4fwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVQ TfTQ 4fRfQfPfOfNfMfLfKfJfIfHfGQ IfEfDfCfBfAf@f?f>f=f<f;f:f9f8fzOsO3h01zW0Q >Q $Q GO2Q nf0O6h01Hb0Q =f0O6h01Hb0Q 9f0O6h01Hb0Q Lf0O6h01Hb0Q AQ (Q AQ BQ 6O1O1S BQ 5O2O1p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflFastModelIwrap16_wrap16_wrap32_predQ 6O1O6Q  Q ?O1p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflFastModel:wrap8_idemQ JO1O6Q @Q BQ *Q EO1O2p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflFastModelEshiftr8_wrap16_wrap32Q 6O1O6Q  Q BO1p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflFastModelCwrap8_wrap16_wrap32Q 6O1O6h02DCb0h02LCb0Q .Q $Q !Q $Q /Q 0Q )frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1fsOsS )O1O3Q 1Q )O1O3eh03HmlW0h07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0r1di0e9ds_statusi0[>ds_pending_bufi0]Cds_pending_buf_sizei0^>ds_pending_outi0Z:ds_pendingi0q7ds_wrapi0>9ds_gzheadi0?:ds_gzindexi0W9ds_methodi0M=ds_last_flushi0m9ds_w_sizei0k9ds_w_bitsi0l9ds_w_maski0n9ds_windowi0p>ds_window_sizei0_7ds_previ0D7ds_headi0J8ds_ins_hi0C<ds_hash_sizei0@<ds_hash_bitsi0A<ds_hash_maski0B=ds_hash_shifti06>ds_block_starti0R?ds_match_lengthi0b=ds_prev_matchi0QBds_match_availablei0h;ds_strstarti0S>ds_match_starti0P<ds_lookaheadi0a>ds_prev_lengthi0UCds_max_chain_lengthi0VAds_max_lazy_matchi0N8ds_leveli0f;ds_strategyi0==ds_good_matchi0X=ds_nice_matchi0<?ds_dyn_ltree_fci0;?ds_dyn_ltree_dli0:?ds_dyn_dtree_fci09?ds_dyn_dtree_dli05=ds_bl_tree_fci04=ds_bl_tree_dli0L=ds_l_max_codei07=ds_d_max_codei03>ds_bl_max_codei02;ds_bl_counti0F7ds_heapi0G;ds_heap_leni0H;ds_heap_maxi088ds_depthi0O>ds_lit_bufsizei0j;ds_sym_nexti0i:ds_sym_endi0Y:ds_opt_leni0d=ds_static_leni0T:ds_matchesi0K9ds_inserti009ds_bi_bufi01;ds_bi_validi0I=ds_high_wateri0c;ds_self_blki0o=ds_window_blki0`;ds_prev_blki0E;ds_head_blki0\Bds_pending_buf_blki0g7ds_strmn0110r0001s110e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10g00gf0O1h03HmlW0h01sW0o")).
Qed.

(* [comment removed for export] *)

Lemma stally_chain_keeps : forall s,
  ds_sym_next (stally_chain s) = ds_sym_next s + 3 /\ ds_sym_end (stally_chain s) = ds_sym_end s
  /\ ds_lookahead (stally_chain s) = ds_lookahead s /\ ds_strstart (stally_chain s) = ds_strstart s
  /\ ds_prev_length (stally_chain s) = ds_prev_length s /\ ds_match_available (stally_chain s) = ds_match_available s
  /\ ds_block_start (stally_chain s) = ds_block_start s /\ ds_match_length (stally_chain s) = ds_match_length s.
Proof.
(*                                                   the replayed term with one more binder in each of its 1 match(es) on DeflateState.deflate_state (the 1.4 slid field) *)
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p'0p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00S  Q  p/I47Corelib4Init5Logic3and00S  p/I47Corelib4Init5Logic2eq00S !p/I47Corelib7Numbers7BinNums1Z00S #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState;ds_sym_nextS $p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState;set_tree_fcS %Q %p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState?set_pending_bufS &p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState<set_sym_nextS 'Q &Q 'Q &Q 'f0p/C56Stdlib6ZArith6BinInt1Z3addS (Q $f0O1S )p/K47Corelib7Numbers7BinNums1Z02S *p/K47Corelib7Numbers7BinNums8positive03S +O1S ,O2S -O2S .p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface7arr_setS /Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState>ds_pending_bufS 0Q .O1Q (p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState>ds_lit_bufsizeS 1Q .O1Q )O2p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface5wrap8S .p/C56Stdlib6ZArith6BinInt1Z6moduloS 2p/C56Stdlib6ZArith6BinInt1Z3subS 3Q 3p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState;ds_strstartS 4f0O1S 5Q ,O2p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=ds_prev_matchS 6f0O1O2S 7Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S 8O1S 9O2S :O1O4O2Q (Q )Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1S ;O1O2S <O2S =Q /Q #Q 0Q =O1Q (Q 1Q =O1Q -O2Q .p/C56Stdlib6ZArith6BinInt1Z3divS -Q :Q *p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1S :O1O2O1O4O2Q (Q )Q *p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive03O1S )O1S =O2S >O2S ?Q /Q #Q 0Q ?O1Q (Q 1Q ?O1Q <O2Q .Q 3p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState>ds_prev_lengthS <f0O1S ?Q =O2S =O1O4O2S @p/K:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState7tree_id01S AQ /Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState7tree_fcS BQ @Q AO2Q (p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface7arr_getS CQ #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=length_code_aS DQ =O3Q *p/K47Corelib7Numbers7BinNums8positive01p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive02p/K47Corelib7Numbers7BinNums8positive03O1O1O1O1O1O1O1O1S =O1O2S Ep/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface6wrap16S FQ (p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState4FreqS GQ @Q AQ EO3Q ,O2O1O4O3S Ep/K:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState7tree_id02S @Q /Q #Q BQ EQ @O2p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState6d_codeS HQ 2Q 3Q 7Q ,O2Q 9O2O1S 9Q FQ (Q GQ EQ @Q 9O3Q ,O2O1O4O3S ,O1Q >O3Q  Q !Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState:ds_sym_endS >Q ,O1Q >f0O1O3Q  Q !Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState<ds_lookaheadS 9Q ,O1Q 9f0O1O3Q  Q !Q #Q 4Q ,O1Q 5O3Q  Q !Q #Q <Q ,O1Q ?O3Q  Q !Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateStateBds_match_availableS ?Q ,O1Q ?f0O1O3Q  Q !Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState>ds_block_startS 5Q ,O1Q 5f0O1O3Q !Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState?ds_match_lengthS EQ ,O1Q Ef0O1O3O2O2O2O2O2O2O2f0Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrS ,Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q ,Q #Q ,Q ,Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #Q ,Q ,Q ,Q ,Q ,Q ,Q #Q #Q #Q ,Q ,Q #Q #Q ,Q #Q #Q #Q #Q #Q #Q #Q #Q #Q #p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel4Prog3blkS ,p/I47Corelib4Init9Datatypes6option00S 7Q ,O1Q 7Q ,O1Q 7Q ,O1Q 7Q ,O1p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00p/K47Corelib4Init5Logic3and01S ,Q !Q #Q (f>Q *Q )O1S 7O2S IQ IO3Q  Q !Q #f=f=O3S JQ  Q !Q #fUfUO3S KQ  Q !Q #fWfWO3S LQ  Q !Q #fTfTO3S MQ  Q !Q #fXfXO3S NQ  Q !Q #f[f[O3S OQ !Q #fZfZO3S PO2S QO2S RO2S SO2S TO2S UO2p/K47Corelib4Init5Logic2eq01S VQ #Q IO2Q ,Q JQ UQ VQ #f=O2Q ,Q KQ TQ VQ #fUO2Q ,Q LQ SQ VQ #fWO2Q ,Q MQ RQ VQ #fTO2Q ,Q NQ QQ VQ #fXO2Q ,Q OQ PQ VQ #f[O2Q VQ #fZO2O4O4O4O4O4O4O4Q  Q !Q #Q $Q %Q %Q &Q 'Q &Q 'Q &Q 'p/K:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state01fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsS 'Q (Q $Q 'O1S &Q *Q +O1S +O2S %O2S VQ /Q #Q 0Q VO1Q (Q 1Q VO1Q &O2Q .Q 2Q 3Q 3Q 4Q 'O1S VQ +O2Q 6Q 'O1O2S 6Q *Q 8O1S 8O2S PO1O4O2Q (Q &Q *Q ;O1O2S ;O2S OQ /Q #Q 0Q OO1Q (Q 1Q OO1Q %O2Q .Q -Q PQ *Q :O1O2O1O4O2Q (Q &Q 7O2S &O2S :Q /Q #Q 0Q :O1Q (Q 1Q :O1Q ;O2Q .Q 3Q <Q 'O1S .Q 7O2S 7O1O4O2S ;Q AQ /Q #Q BQ ;Q AO2Q (Q CQ #Q DQ 7O3Q *Q =O1O2S =Q FQ (Q GQ ;Q AQ =O3Q +O2O1O4O3S =Q @Q /Q #Q BQ =Q @O2Q HQ 2Q 3Q 6Q +O2Q 8O2O1S 8Q FQ (Q GQ =Q @Q 8O3Q +O2O1O4O3S +O1Q &O3Q  Q !Q #Q >Q +O1Q >Q 'O1O3Q  Q !Q #Q 9Q +O1Q 9Q 'O1O3Q  Q !Q #Q 4Q +O1Q VO3Q  Q !Q #Q <Q +O1Q .O3Q  Q !Q #Q ?Q +O1Q ?Q 'O1O3Q  Q !Q #Q 5Q +O1Q 5Q 'O1O3Q !Q #Q EQ +O1Q EQ 'O1O3O2O2O2O2O2O2O2eh07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0r1di0e9ds_statusi0[>ds_pending_bufi0]Cds_pending_buf_sizei0^>ds_pending_outi0Z:ds_pendingi0q7ds_wrapi0>9ds_gzheadi0?:ds_gzindexi0W9ds_methodi0M=ds_last_flushi0m9ds_w_sizei0k9ds_w_bitsi0l9ds_w_maski0n9ds_windowi0p>ds_window_sizei0_7ds_previ0D7ds_headi0J8ds_ins_hi0C<ds_hash_sizei0@<ds_hash_bitsi0A<ds_hash_maski0B=ds_hash_shifti06>ds_block_starti0R?ds_match_lengthi0b=ds_prev_matchi0QBds_match_availablei0h;ds_strstarti0S>ds_match_starti0P<ds_lookaheadi0a>ds_prev_lengthi0UCds_max_chain_lengthi0VAds_max_lazy_matchi0N8ds_leveli0f;ds_strategyi0==ds_good_matchi0X=ds_nice_matchi0<?ds_dyn_ltree_fci0;?ds_dyn_ltree_dli0:?ds_dyn_dtree_fci09?ds_dyn_dtree_dli05=ds_bl_tree_fci04=ds_bl_tree_dli0L=ds_l_max_codei07=ds_d_max_codei03>ds_bl_max_codei02;ds_bl_counti0F7ds_heapi0G;ds_heap_leni0H;ds_heap_maxi088ds_depthi0O>ds_lit_bufsizei0j;ds_sym_nexti0i:ds_sym_endi0Y:ds_opt_leni0d=ds_static_leni0T:ds_matchesi0K9ds_inserti009ds_bi_bufi01;ds_bi_validi0I=ds_high_wateri0c;ds_self_blki0o=ds_window_blki0`;ds_prev_blki0E;ds_head_blki0\Bds_pending_buf_blki0g7ds_strmn0110r0101s110e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10g00gQ  Q !Q #Q $p/c:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel=DeflSlowModel<stally_chainf0O1S 'O1Q (Q $f0O1Q *Q )O1O2O3Q  Q !Q #Q >Q 'O1Q >f0O1O3Q  Q !Q #Q 9Q 'O1Q 9f0O1O3Q  Q !Q #Q 4Q 'O1Q 4f0O1O3Q  Q !Q #Q <Q 'O1Q <f0O1O3Q  Q !Q #Q ?Q 'O1Q ?f0O1O3Q  Q !Q #Q 5Q 'O1Q 5f0O1O3Q !Q #Q EQ 'O1Q Ef0O1O3O2O2O2O2O2O2O2eh01sW0o")).
Qed.

Lemma stally_core_keeps : forall s, 0 <= ds_prev_length s - 3 < 256 ->
  ds_sym_next (fst (stally_core s)) = ds_sym_next s + 3 /\ ds_sym_end (fst (stally_core s)) = ds_sym_end s
  /\ ds_lookahead (fst (stally_core s)) = ds_lookahead s /\ ds_strstart (fst (stally_core s)) = ds_strstart s
  /\ ds_prev_length (fst (stally_core s)) = ds_prev_length s /\ ds_match_available (fst (stally_core s)) = ds_match_available s
  /\ ds_block_start (fst (stally_core s)) = ds_block_start s /\ ds_match_length (fst (stally_core s)) = ds_match_length s.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflSlowModel ()) [] "##'oh01Hh11dh21sp;1p;2p;3p;6g002?j1;Tg003dj1G!s/#4Ij16!s/$gj2=!s/#R;j2F!s/#5Dj10!s/$ij2D!s/#6Ej21!s/#8Cj1>!s/#dCj17!s/#=ej2<Tg013Yj19!s/#5:j1:!sA#jRj13!s8#6]j15!s/#8Fj18!s/#9kj14!s/#>lj1E!t1$`j1C!s/#1bj3B!sA#@Vj2A!s8$Dj6@!s/#IIj3?!s/#Y=f1R0f0R13?p=2g00WWR!s,$9%;1R3g00\AR4#G#6R5'=R6'F%04#0!s$06,D6'1P2%>0%71f2R6#7/<5'2%91%96'2%:1%:!s-#31%3!s-#;6,23%51%5!s4#81%8!s-#41%46'2'1!s$/X12%E0!tV#f%C05B21A01E@W0W2o"). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition sistep (s : deflate_state) (max_insert : Z) : deflate_state :=
  let s1 := set_strstart s (ds_strstart s + 1) in
  let s2 := if Z.leb (ds_strstart s1) max_insert then fst (insert_string s1 (ds_strstart s1)) else s1 in
  set_prev_length s2 (ds_prev_length s2 - 1).

Lemma deflate_slow_insert_step : forall f s mi,
  deflate_slow_insert (S f) s mi =
    (let s' := sistep s mi in if negb (Z.eqb (ds_prev_length s') 0) then deflate_slow_insert f s' mi else s').
Proof.
ltac2:(KReplay.run1 (kr_t_DeflSlowModel ()) [] "h01fh12mih21sh32s'p;2p;1p;3g01B=j25Tg002?j14Tg01C[j20Tg01D8j11Tg01DVj33Tg00Amj22Tg01F>g00WWR0g00Y=f1R1f0R2'5P0g00\fP0%42g00W9'0#1f3?321P2n0100000020000b3,20W1W2W0o"). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition sdispatch (s : deflate_state) : deflate_state * loop_out :=
  if Z.leb MIN_MATCH (ds_prev_length s) && Z.leb (ds_match_length s) (ds_prev_length s) then
    let max_insert := wrap32 (ds_strstart s + ds_lookahead s - MIN_MATCH) in
    let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - 1 - ds_prev_match s))
                                        (ds_prev_length s - MIN_MATCH) in
    let s := set_lookahead s (wrap32 (ds_lookahead s - (ds_prev_length s - 1))) in
    let s := set_prev_length s (ds_prev_length s - 2) in
    let s := deflate_slow_insert (Z.to_nat (ds_prev_length s)) s max_insert in
    let s := set_match_available s 0 in
    let s := set_match_length s (MIN_MATCH - 1) in
    let s := set_strstart s (ds_strstart s + 1) in
    if bflush then
      let '(s, r) := flush_block s 0 in
      match r with Some bs => (s, LRet bs) | None => (s, LCont) end
    else (s, LCont)
  else if negb (Z.eqb (ds_match_available s) 0) then
    let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s - 1)) in
    let s := if bflush then flush_block_only s 0 else s in
    let s := set_strstart s (ds_strstart s + 1) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    if Z.eqb (cs_avail_out (ds_strm s)) 0 then (s, LRet need_more) else (s, LCont)
  else
    let s := set_match_available s 1 in
    let s := set_strstart s (ds_strstart s + 1) in
    let s := set_lookahead s (ds_lookahead s - 1) in
    (s, LCont).

(* [comment removed for export] *)
Definition slow_p2 (s : deflate_state) (hash_head : Z) : deflate_state * loop_out :=
  let s := set_prev_length s (ds_match_length s) in
  let s := set_prev_match s (ds_match_start s) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s :=
    if negb (Z.eqb hash_head NIL) && Z.ltb (ds_prev_length s) (ds_max_lazy_match s)
       && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD)
    then
      let '(s, ml) := longest_match s hash_head in
      let s := set_match_length s ml in
      if Z.leb (ds_match_length s) 5
         && (Z.eqb (ds_strategy s) Z_FILTERED
             || (Z.eqb (ds_match_length s) MIN_MATCH
                 && Z.ltb TOO_FAR (wrap32 (ds_strstart s - ds_match_start s))))
      then set_match_length s (MIN_MATCH - 1)
      else s
    else s in
  sdispatch s.

(* [comment removed for export] *)
Definition slow_p1 (s : deflate_state) : deflate_state * loop_out :=
  let '(s, hash_head) :=
    if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL) in
  slow_p2 s hash_head.

Lemma deflate_slow_body_eq : forall s flush,
  deflate_slow_body s flush =
    if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD then
      let s1 := fill_window s in
      if Z.ltb (ds_lookahead s1) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH then (s1, LRet need_more)
      else if Z.eqb (ds_lookahead s1) 0 then (s1, LBreak)
      else slow_p1 s1
    else slow_p1 s.
Proof.
ltac2:(KReplay.run1z (kr_t_DeflSlowModel ()) [] "##F+p'0h01bi001bh15flushh21si011sh32s1i026b!s>$i032bsi045earlyi059hash_headi062mli071oi081ri091xp;1p;2p;3p;4g015:j13Tg01F]j29!s/#G:R0j2JTg009gR1j1O!s<$Zj1>!s/#C[j28!s/#I9j24!s/$Wj1T!s/#K6j2S!s/$Xj1\!sg#jRj10!s8#L:j26!s/#D8j1M!s/#9kj1F!s/#M[j2L!s/#OAj1K!s/#Pfj2U!se#4Ij1I!s/$gj21!sA#RKj2A!s8#2?j1;!s8#T2j1R!s8#>Bj1=!s8#UZj1Q!s/#W:j2@!s/$Wj2P!sJ#5Dj1_!s/#3dj1^!sA#Y8j1]!s/#ZZj2[!sA#l4j1Z!s8#[7j3Y!s/#\Tj2H!s/#^8j1X!sJ#=ej2E!uE$Vj3i!sA$Xj2W!s/#`Bj2N!s/#aej2h!s/#6]j1g!s/#cEj1f!se#Soj3e!s8#dej2d!s/#fAj2c!s/#gej1b!s/#iCj1a!sS#IIj3C!s/#Amj2D!sA#jfj2`!s/#lLj1V!s/#mkj4?!sJ#WWR2f2R3f1R4f0R5C?p=2!s>#9R6,85p=<P2g01nKR7P4P!sE$:g01ojR8/@5p=5!sE#0Y=R9P5g021JR:!sJ#7P2P7!s8$2d!s6#G!s6+4CR;!s8#B%34R<g025bR='9R>g00\fR?P?1J27R@P0P2%O7RAP@!s9$ARBP5P?PBf3RC#>RD#3RE/9=g027FRF,83'4RGg028a#TRH,S7RI92AD!sY#%<ERJ1S7;R;!s9#%\7RK!s/#n010!s#$2!s'#!s41A2ACK!s91P1P7P@P51:35!tm#P9!tj&9R7%5<%04,64%74!s\2?!sL#P2185:#M%F4,L4RL%KL'U!ui#ARL#IRM,18RN'ARO#;%RO'9'4%0O/15#=%QO/1='@'4!tB&21PO5!sx$A45RP#FRQ%_LRL#^#I'@%]Pg02:B'818Q8g02;]%0P%KP'1#=!s~#'['41APNPP!tv1RPn20011090001201!s2#6PO!sL2O#;RQ#5%FO/@Q!tb&?P@!t|$MRR%ZO!t7#11Q85YO!ur$!vJ$g02=!s_#OP@%;4/1M,1<#=,H4R<%;<%IL'1'!u:#;#X!vK%3!vK$C,LCR:%K:'U/ANR:!v<#:!v<%:/13!v<#:!v<4:3P!uB9:!uB2:#0%3:'E/18#=7iL/W6!t4#N%0N/EM'NRN/h6P1PQ!u<#%T5,:3%G4n!st$8!sl#1010300!t;68%GNn!s/#2!t<$101!sK01!sK$!vX%gO#<#M!vg+fO=e9R,dO!yO'P51c46P4!su-!u3#6%06!tt%6%36/1M'HR6#b#a#<1:6H%G6!{E2!ts521WOMRO!x&#!so$O%3O!so$#G!sb-!u2#!s40RM!uB65!v5%4!v5'701RO!sN64!y&&!s+#G1:DHRG!s2$J%BD!|c,P7%5E%0D,6D%7!}^2P!tM9!sJ/1!s41!s~03C#5%0C,6C%7C!t$R1013CP5%>3RC#3RD/9=184FRF'4REP?P?!t8$!#4a#PBP5f4#>R6=2AI!#44#36RR#<RNA2A6;!s'#K!#4/>P!v\>!xO#!s0$N%B6RN!vV1R%06,66%76!uTGR6!vX?5C!t<#D@GPJ!uU65#>RJ=2A!uC#JK!u5M%BJ!wY1J!wY#J,6J%7J!x[U!ts'N1D@6!|4$00!|8%1b0!s63!u90EA2AC!wc%<DRB!s4#;!#8G5!uPLE1:C!w_%B%BC!w]1D!z3[!w[7e!v^13!v^#3,63%73!t+G,D@!v6-1!v6#1`4!}K%>%>4!#49%35R>/9=/4F1:5!uN$%<>%B5%V5!v??b3%V!#;K1!u%#X19X22o"). Qed.

Lemma deflate_slow_loop_step : forall f s flush,
  deflate_slow_loop (S f) s flush =
    (let '(s', o) := deflate_slow_body s flush in
     match o with
     | LCont => deflate_slow_loop f s' flush
     | LBreak => (s', None)
     | LRet bs => (s', Some bs)
     end).
Proof.
ltac2:(KReplay.run1 (kr_t_DeflSlowModel ()) [] "p'0h01fh15flushh21si002bsi011oi022s'i031xp;1p;2p;3p;4g009gj17Tg01G:R0j26Tg01jfj22Tg02>\j31Tg01KXj15Tg01mkj40Tg01K6j23Tg00Amj24Tg01F>g00WWR1g00Y=g02=;R2#7R3,61R4P0P1g01nKR0P4f1R5f0R6'2P0P4P6f4f2R4715P1P3P5%52C0P1P3P41326C0n011010003000010100n2001103000120102101'4W1W2W0o"). Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma ml_set_look : forall s v, ds_match_length (set_lookahead s v) = ds_match_length s.
Proof.
(*                                                   the replayed term with one more binder in each of its 1 match(es) on DeflateState.deflate_state (the 1.4 slid field) *)
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p'0p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00S  p/I47Corelib7Numbers7BinNums1Z00S !Q  p/I47Corelib4Init5Logic2eq00Q !p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState?ds_match_lengthS  p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=set_lookaheadf0f1O2O1Q  f0O1O3f1Q !p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrS #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q #Q !Q #Q #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q #Q #Q #Q #Q #Q #Q !Q !Q !Q #Q #Q !Q !Q #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel4Prog3blkS #p/I47Corelib4Init9Datatypes6option00S $Q #O1Q $Q #O1Q $Q #O1Q $Q #O1p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00p/K47Corelib4Init5Logic2eq01Q !Q  p/K:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state01fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsO1O2h07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0r1di0e9ds_statusi0[>ds_pending_bufi0]Cds_pending_buf_sizei0^>ds_pending_outi0Z:ds_pendingi0q7ds_wrapi0>9ds_gzheadi0?:ds_gzindexi0W9ds_methodi0M=ds_last_flushi0m9ds_w_sizei0k9ds_w_bitsi0l9ds_w_maski0n9ds_windowi0p>ds_window_sizei0_7ds_previ0D7ds_headi0J8ds_ins_hi0C<ds_hash_sizei0@<ds_hash_bitsi0A<ds_hash_maski0B=ds_hash_shifti06>ds_block_starti0R?ds_match_lengthi0b=ds_prev_matchi0QBds_match_availablei0h;ds_strstarti0S>ds_match_starti0P<ds_lookaheadi0a>ds_prev_lengthi0UCds_max_chain_lengthi0VAds_max_lazy_matchi0N8ds_leveli0f;ds_strategyi0==ds_good_matchi0X=ds_nice_matchi0<?ds_dyn_ltree_fci0;?ds_dyn_ltree_dli0:?ds_dyn_dtree_fci09?ds_dyn_dtree_dli05=ds_bl_tree_fci04=ds_bl_tree_dli0L=ds_l_max_codei07=ds_d_max_codei03>ds_bl_max_codei02;ds_bl_counti0F7ds_heapi0G;ds_heap_leni0H;ds_heap_maxi088ds_depthi0O>ds_lit_bufsizei0j;ds_sym_nexti0i:ds_sym_endi0Y:ds_opt_leni0d=ds_static_leni0T:ds_matchesi0K9ds_inserti009ds_bi_bufi01;ds_bi_validi0I=ds_high_wateri0c;ds_self_blki0o=ds_window_blki0`;ds_prev_blki0E;ds_head_blki0\Bds_pending_buf_blki0g7ds_strmn0110r0001s010e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10g00gh01vW0h01sW0o")).
Qed.
Lemma str_set_look : forall s v, ds_strstart (set_lookahead s v) = ds_strstart s.
Proof.
(*                                                   the replayed term with one more binder in each of its 1 match(es) on DeflateState.deflate_state (the 1.4 slid field) *)
ltac2:(Std.exact_no_check (KReplay.decode (KReplay.kr_secs []) "p% p'0p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state00S  p/I47Corelib7Numbers7BinNums1Z00S !Q  p/I47Corelib4Init5Logic2eq00Q !p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState;ds_strstartS  p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=set_lookaheadf0f1O2O1Q  f0O1O3f1Q !p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arrS #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q #Q !Q #Q #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !Q #Q #Q #Q #Q #Q #Q !Q !Q !Q #Q #Q !Q !Q #Q !Q !Q !Q !Q !Q !Q !Q !Q !Q !p/C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel4Prog3blkS #p/I47Corelib4Init9Datatypes6option00S $Q #O1Q $Q #O1Q $Q #O1Q $Q #O1p/I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00p/K47Corelib4Init5Logic2eq01Q !Q  p/K:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=deflate_state01fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0frOsO1O2h07ds_strmW0h0Bds_pending_buf_blkW0h0;ds_head_blkW0h0;ds_prev_blkW0h0=ds_window_blkW0h0;ds_self_blkW0h0=ds_high_waterW0h0;ds_bi_validW0h09ds_bi_bufW0h09ds_insertW0h0:ds_matchesW0h0=ds_static_lenW0h0:ds_opt_lenW0h0:ds_sym_endW0h0;ds_sym_nextW0h0>ds_lit_bufsizeW0h08ds_depthW0h0;ds_heap_maxW0h0;ds_heap_lenW0h07ds_heapW0h0;ds_bl_countW0h0>ds_bl_max_codeW0h0=ds_d_max_codeW0h0=ds_l_max_codeW0h0=ds_bl_tree_dlW0h0=ds_bl_tree_fcW0h0?ds_dyn_dtree_dlW0h0?ds_dyn_dtree_fcW0h0?ds_dyn_ltree_dlW0h0?ds_dyn_ltree_fcW0h0=ds_nice_matchW0h0=ds_good_matchW0h0;ds_strategyW0h08ds_levelW0h0Ads_max_lazy_matchW0h0Cds_max_chain_lengthW0h0>ds_prev_lengthW0h0<ds_lookaheadW0h0>ds_match_startW0h0;ds_strstartW0h0Bds_match_availableW0h0=ds_prev_matchW0h0?ds_match_lengthW0h0>ds_block_startW0h0=ds_hash_shiftW0h0<ds_hash_maskW0h0<ds_hash_bitsW0h0<ds_hash_sizeW0h08ds_ins_hW0h07ds_headW0h07ds_prevW0h0>ds_window_sizeW0h09ds_windowW0h09ds_w_maskW0h09ds_w_bitsW0h09ds_w_sizeW0h0=ds_last_flushW0h09ds_methodW0h0:ds_gzindexW0h09ds_gzheadW0h07ds_wrapW0h0:ds_pendingW0h0>ds_pending_outW0h0Cds_pending_buf_sizeW0h0>ds_pending_bufW0h09ds_statusW0frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1Ori0r1di0e9ds_statusi0[>ds_pending_bufi0]Cds_pending_buf_sizei0^>ds_pending_outi0Z:ds_pendingi0q7ds_wrapi0>9ds_gzheadi0?:ds_gzindexi0W9ds_methodi0M=ds_last_flushi0m9ds_w_sizei0k9ds_w_bitsi0l9ds_w_maski0n9ds_windowi0p>ds_window_sizei0_7ds_previ0D7ds_headi0J8ds_ins_hi0C<ds_hash_sizei0@<ds_hash_bitsi0A<ds_hash_maski0B=ds_hash_shifti06>ds_block_starti0R?ds_match_lengthi0b=ds_prev_matchi0QBds_match_availablei0h;ds_strstarti0S>ds_match_starti0P<ds_lookaheadi0a>ds_prev_lengthi0UCds_max_chain_lengthi0VAds_max_lazy_matchi0N8ds_leveli0f;ds_strategyi0==ds_good_matchi0X=ds_nice_matchi0<?ds_dyn_ltree_fci0;?ds_dyn_ltree_dli0:?ds_dyn_dtree_fci09?ds_dyn_dtree_dli05=ds_bl_tree_fci04=ds_bl_tree_dli0L=ds_l_max_codei07=ds_d_max_codei03>ds_bl_max_codei02;ds_bl_counti0F7ds_heapi0G;ds_heap_leni0H;ds_heap_maxi088ds_depthi0O>ds_lit_bufsizei0j;ds_sym_nexti0i:ds_sym_endi0Y:ds_opt_leni0d=ds_static_leni0T:ds_matchesi0K9ds_inserti009ds_bi_bufi01;ds_bi_validi0I=ds_high_wateri0c;ds_self_blki0o=ds_window_blki0`;ds_prev_blki0E;ds_head_blki0\Bds_pending_buf_blki0g7ds_strmn0110r0001s010e10[10]10^10Z10q10>10?10W10M10m10k10l10n10p10_10D10J10C10@10A10B10610R10b10Q10h10S10P10a10U10V10N10f10=10X10<10;10:10910510410L10710310210F10G10H10810O10j10i10Y10d10T10K10010110I10c10o10`10E10\10g00gh01vW0h01sW0o")).
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
