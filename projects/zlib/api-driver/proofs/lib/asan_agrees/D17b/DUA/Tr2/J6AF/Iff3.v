(*      SPEED EDITION 2 (           ,           ; proof only, statements and About SAME as edition 1         ): the Hh1 bound's nia after keep_on3 (only the hypotheses on hold / bits / the input byte), the old nia as the fallback; six single-goal store-region / value-bound / side-condition closers run WITHOUT the failing context-cut fast path, as obF_sok / obF_vb / obF_sc word for word but one sentence per part (7 / 7 / 26 / 26 / 13 / 12 parts, last part first). *)
(*      SPEED EDITION 1 (           , round c41; proof only, statements SAME): a text-local open split symexF_open (                  word for word, its assertions left open) with shape-dispatched closers, the slow all: sentences one goal per sentence;            's text-local sh_sep fast variants (sh_sepq, from its placed           , word for word); the store-region / value-bound / side-condition closers after one context cut with the plain closer as the fallback; the zalu_srl_small / land_negmask rewrites tried by lia first with the old subst / nia last; the zify flag lines #[local] (the     's              ). Published PROVISIONAL under the     's        TfA       ; a further speed edition follows as SUPERSEDES. *)
(*         (          ;                  from J6A/If6a_3.v md5         ): the Walk section over
   J6AF/IfCtxF.iff_preA (the footprint in the record), in the footprint form (symexF / mstepsF). Normal mode;
   top-level definitions stay J6A's. *)
(*         (ASan (B) re-walk,           ): ASan inflate_fast's length / distance decode blocks (the twins of
   J6U/If6_3.v's): the length base and extra bits (LEN, which spills s0 / t4 to 48 / 56(sp)), the refill before the
   distance (DRF), the distance-code lookup (DLK, the join DJD, the second level DL2).
   - KCa: the loop constants that no path of the loop ever overwrites (KREGSa less the exit pointers t2 / t3 / t4 /
     t5 / s0 / s2, which the length and copy paths spill to the frame and reload);
   - the frame spills extend the saved-slot list: MEMIa (SVlen ZP SV) holds the spilled exit pointers as frame
     slots, so every later block (SV-polymorphic) keeps them; MEMI_unspillA drops them again after the reloads. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require If6_2 If6_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpeca IfSpec6a InflRod6a IfShA If6a_1 If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfCtxF IfFpTacF IfShF Iff1 Iff2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Iff3 () := KReplay.lz_vm "#$|zI47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!sd>3na!t'$5stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrC<!stT4D17b3DUA3Tr23J6A;InffastCtxa6MEMINV!s}dD6A6Segs6a8s6a_segs!uom7arr_len!sxf<InflateState9ic_outbuf!x525Logic3and00!w8s4F!w6g!s{23FF1C9!szT2E16SymAux6fcells!uctSVok!tgZMemRel5!tf$!~,>Z!}`/!#356!sEB1!zfrget!yd82eq00C56Stdlib6ZArith6BinInt1Z2le!uZ@1!s`>t!w|g6If6a_37sv_free!t=<3add!#5pF1K!#8p@!w\=!#8p$1C8!uKT7CatExec6wbytes!z6Y:SymEx2Expr2zwC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tO$K!#3\;1!wyc4J6AF6IfCtxF=FINV_store_sp!x{g8If!{D$a6LFIX6a!szqD!szu8ROD6a_LO!s|wHI!s|p9IMG6a_TOP!|1B!~R=>pow_pos_nonneg!#;^r;is_distbits!~g=pow!#5?74True!#5A=:pow!u/'4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!v$s:is_len!v#$!t%r7is_bit!#3'82eq01!#E2;:comparison!w->7!sL%eI!w'5:ZM!s1';!s\%!uG$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#K#<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#<%=!ur$!#<i<!#K[&2!v{<8B!uI&C!yL@CZ!sT$Checker_sou!wX?bool!#NQ-!sF81!t@A=!t@0C!zH<4find!vbE3!#3P<of_nat!#Gt_;!#Gt$_cons!#F|_?cell_write_sameK!vB@!~&02!z-D5Psatz06!sOK2!tLN1!#3P?3!sD@!|8J5!xTE7C>!#BEe4Iff33FXG4WalkB!xJ&!#BN$freeAC!#7i68eq_ind_rC!}D<length!#Fg]D!sh%_!#EL/!|&+5Lists4List2In!#K[8or00!u586!u5%!#5}E5!#FJn<out!#FI+!#HK95Riscv7Prelude5bvmap!#Lrm3KCa!}lV3J6S:!#RZ+6ffx_of!soZ8ISLayout<codeptr_addr!#@mycode!#Drz!t&j;!t&&Fast7x_dmask!|GV8PropExec4getrK!#a~C1K!#F`<1C!se@4BvWf!#9\;4land!y{e8ctab_len!}:h5IfShF?!w}'_cellsA!~=o9MEMI_FINV!#Gus!u$$!#=Na:!#8&%get!ulo:!ul$saved!#>L_4cell!#NO<sub!yhZ7InflMem?land_ones_range!sub>!z\$read_!#PY@mul!#?BM3!#@?J4!#>`=3Pol!~=/!#_Z53!#?nH!#JiF!#ILE5!#al9x00!#5?^3rdn!#J-C1!#]}Rbytes_le_to_Z!#k]s!~%$!yH$!{5b!so+!{5&!z?;=pow_le_mono_rC;!~Ya7ShadowA3SHB!#;Aq6x_last!s|r5x_end!#:J=xor!#d{c5zaluwK!#CY?5Instr5aluop03I!tAU4LibA5ExecF7mstepsF!|Ma4mkst!#utm7s6a_rom!vmY9!vm%Tac6reg_in!#SZA2!#>Um8memi_shf!~Ms8ic_input!#x,ts_window!~0k4shz0!~}lshz!x-,!#Nk$7ListDef6Forall02I!#@][Ex28sidecond00C!snac_denot!ztc3mkE!#Rm;3app!{}dNoVals!smc2F0!uadF0'K!x'i5K!#6zb4e!#an$!sni:!snj3!snj9!snj6!snj1!xfj1!#;sF;branch_!sX$2!ztc=symex!#I%$l!#Af<9mod_small!#e_5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#`$8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~E!#5V[!$$A-ed!#^Hf5IfShA;ctab_sh0_rd!#Rnn>ifp_r!#[e'!#;KB1!#:[_9scs!#:\h=!t^%_o!{5%!stb7pins_okI!#3{h0!#RsJ5!sOK7!zKev!vDd8vb_go!#=ie8f!soj7rg!so$!#Bx_6region00K!slg!|/a7flat_ok!#Bw<snd!t0`6sok!t/@fst!#[c<div!$+VBdiv!$+VI7div_mod!#8g73no!tV==mod_pos_bou!#S3=!sM$neg!sM25!#8c$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#\UE7!#\275False0!#FQc8!{`&!|QW!#TG,6acc_i!#i$fBA7IfFpTac8acc_base!uw3Peano2l!$3V54Znat5Nat2Z6inj_le!t`p7acc_shf!w;Y7!w;%F7accs_!$G%Z!sl'8run_accs!#u{l26fast!#u~W!yj04RVal!skc;entry_state!vHa<symexF!$-O$!#7B_9sym!t`%01!#8y`s!uT$00I!t]j!#Ub`3run!$Ys=N00!#um@;bv_unsigned!sPA5bv_eq!#:y`reg!|M]!wG+_reg!#>vdchang!#r`Z!sn-sr_pi!$2v[!sn%5sr_i!#=kainv!vyc4s_pc!sh`9mem!#IT^!v-+_log!$B%9x!$N,d!$,4,9KCa_frame!$2U;tra!xNb6sr_getC3!|o%7tactics<f_equal_hel!#_Rc:!#hQ$_!#ymd<!#xv+op!#~Wxop!trb=!sm&!#{_hzalu_srl!#Y;%!wPX!#Oi-zalu!#piM7!#GF@po!#vxb>shiftr_lt_pow2!|Mn6djd_pc!u7<8eqb_spec!$D};7reflect!$Li=3eqb!#Kt;4negb!#aai5!wO=add_0_r!t7j@!snj<!snj4!{Zd6szwrap!$&7D4!#6H\Aux>!t5%32!}a&!#uSrcode_v!#G&W!$090!sn&!#4N$!#P:E1!#5gc!#7['val!~@n<land_negmask!z,j;!snj8!snjA!#lIS1!#QTo;!#QT%_mod".
Local Ltac symexF_acc ::= acc_fastF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** frame slots the walk may store into: none of the slot list's ranges meets [o, o + w) *)
(* the length path's spills: s0 (the shadow pointer of avail_out) at 48(sp), t4 (&next_out) at 56(sp) *)
(** where the distance-code join DJD goes: distance base, invalid code, second level *)
Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_preA RNG s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFIX6a DFIX6a S (is_lencode s)).
Local Notation DC := (codeptr_addr LFIX6a DFIX6a S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.ffshA s6a_segs mem sp ZP S I0 P0 WB (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) LFIX6a DFIX6a.
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrA.img_hi <= sp := proj1 (ifp_sp C). Let Hsp1 : sp + 240 < 2 ^ 63 := proj2 (ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (ifp_ZP C).
Let HS0 : 0 < S := proj1 (ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (ifp_S C).
Let HI0 : 0 <= I0 := proj1 (ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (ifp_WB C)).
Let Hd_spZ := ifp_d_spZ C. Let Hd_spS := ifp_d_spS C. Let Hd_spI := ifp_d_spI C. Let Hd_spP := ifp_d_spP C. Let Hd_spW := ifp_d_spW C.
Let Hd_PZ := ifp_d_PZ C. Let Hd_PS := ifp_d_PS C. Let Hd_PI := ifp_d_PI C. Let Hd_PW := ifp_d_PW C.
Let Hd_ZS := ifp_d_ZS C. Let Hd_ZI := ifp_d_ZI C. Let Hd_ZW := ifp_d_ZW C. Let Hd_SI := ifp_d_SI C. Let Hd_SW := ifp_d_SW C.
Let Hmap_sp := ifp_map_sp C. Let Hmap_P := ifp_map_P C. Let Hmap_Z := ifp_map_Z C. Let Hmap_S := ifp_map_S C.
Let Hnin0 : 0 <= ic_next_in c := proj1 (proj1 (ifp_r_in C)). Let Hnin1 : ic_next_in c <= IN := proj2 (proj1 (ifp_r_in C)).
Let Hain0 : 0 <= ic_avail_in c := proj1 (proj2 (ifp_r_in C)). Let Hain1 : ic_avail_in c < 2 ^ 32 := proj2 (proj2 (ifp_r_in C)).
Let Hnout0 : 0 <= ic_next_out c := proj1 (ifp_r_out C). Let Haout0 : 0 <= ic_avail_out c := proj1 (proj2 (ifp_r_out C)).
Let Hroom : ic_next_out c + ic_avail_out c <= ON := proj2 (proj2 (ifp_r_out C)).
Let Hbeg0 : 0 <= ir_out r - ic_avail_out c := proj1 (ifp_r_start C). Let Hbeg1 : ir_out r - ic_avail_out c <= ic_next_out c := proj2 (ifp_r_start C).
Let HON : ON < 2 ^ 32 := ifp_r_room C.
Let Hhold0 : 0 <= is_hold s := proj1 (ifp_r_hold C). Let Hhold1 : is_hold s < 2 ^ is_bits s := proj2 (ifp_r_hold C).
Let Hbits0 : 0 <= is_bits s := proj1 (ifp_r_bits C). Let Hbits1 : is_bits s < 64 := proj2 (ifp_r_bits C).
Let Hwsize0 : 0 <= is_wsize s := proj1 (proj1 (ifp_r_w C)). Let Hwsize1 : is_wsize s < 2 ^ 31 := proj2 (proj1 (ifp_r_w C)).
Let Hwhave0 : 0 <= is_whave s := proj1 (proj1 (proj2 (ifp_r_w C))). Let Hwhave1 : is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (ifp_r_w C))).
Let Hwnext0 : 0 <= is_wnext s := proj1 (proj2 (proj2 (ifp_r_w C))). Let Hwnext1 : is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (ifp_r_w C))).
Let Hlenbits0 : 0 <= is_lenbits s := proj1 (proj1 (ifp_r_lb C)). Let Hlenbits1 : is_lenbits s <= 15 := proj2 (proj1 (ifp_r_lb C)).
Let Hdistbits0 : 0 <= is_distbits s := proj1 (proj2 (ifp_r_lb C)). Let Hdistbits1 : is_distbits s <= 15 := proj2 (proj2 (ifp_r_lb C)).
Let Hsane0 : 0 <= is_sane s := proj1 (ifp_r_sane C). Let Hsane1 : is_sane s < 2 ^ 31 := proj2 (ifp_r_sane C).
Let Hlmask0 : 0 <= x_lmask X := proj1 (ffx_lmask_range C). Let Hlmask1 : x_lmask X < 65536 := proj2 (ffx_lmask_range C).
Let Hdmask0 : 0 <= x_dmask X := proj1 (ffx_dmask_range C). Let Hdmask1 : x_dmask X < 65536 := proj2 (ffx_dmask_range C).
Let Hlast0 : 0 <= x_last X := proj1 (ffx_last_range C). Let Hlast1 : x_last X <= IN + 2 ^ 32 := proj2 (ffx_last_range C).
Let Hend0 : 0 <= x_end X := proj1 (ffx_end_range C). Let Hend1 : x_end X <= ON + 2 ^ 32 := proj2 (ffx_end_range C).
Let Hxbeg0 : 0 <= x_beg X := proj1 (ffx_beg_range C). Let Hxbeg1 : x_beg X <= ic_next_out c := proj2 (ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (dc_bounds C)).
Let Hhold64 : is_hold s < 2 ^ 64 := hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ is_lenbits s := proj1 (lenbits_pow C). Let Hpow_lb1 : 2 ^ is_lenbits s <= 32768 := proj2 (lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ is_distbits s := proj1 (distbits_pow C). Let Hpow_db1 : 2 ^ is_distbits s <= 32768 := proj2 (distbits_pow C).
Let Hlmask_eq : x_lmask X = 2 ^ is_lenbits s - 1 := ffx_lmask_eq C. Let Hdmask_eq : x_dmask X = 2 ^ is_distbits s - 1 := ffx_dmask_eq C.
Let Hbeg_eq : x_beg X = ic_next_out c - (ir_out r - ic_avail_out c) := ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).
(* the footprint (J6AF/IfCtxF's record, J6AF/IfShF's code tables) *)
Let Rgf := ifp_rgf C. Let RgZ := ifp_rgZ C. Let RgS := ifp_rgS C. Let RgI := ifp_rgI C. Let RgP := ifp_rgP C.
Let RgW := ifp_rgW C. Let RgL := ifp_rgL C. Let RgD := ifp_rgD C. Let Rgimg := ifp_rgimg C.
Let RsZ := ifp_rsZ C. Let RsS := ifp_rsS C. Let RsI := ifp_rsI C. Let RsP := ifp_rsP C. Let RsW := ifp_rsW C.
Let RsL := ifp_rsL C. Let RsD := ifp_rsD C.
Let Rlc := lc_rng C. Let Rdc := dc_rng C. Let Rslc := lc_rsh C. Let Rsdc := dc_rsh C.
Local Ltac acc_fastF_hook ::= first [ faddr_acc C | win_acc C ].
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF.IfShF.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31 & K7 & K28 & K29 & K30 & K8 & K18).
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (ifp_r_lencode C) | exact (ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 0); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 1); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 2); ct0fin]
        | solve [eapply (ctab_sh0_rd s6a_segs _ LFIX6a DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@KREGSa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Notation MEMIa := (@MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Local Notation KC := (@KCa sp ZP S I0 P0 X (is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K9 & K12 & K19 & K27 & K26 & K25 & K24 & K20 & K5 & K31).
(* a code-table entry byte's shadow read against a frame store (IfShA.ctab_sh_sep) *)
Local Ltac ctsep cp i :=
  first [ solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 0 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 1 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 2 _ sp 240); ct0fin]
        | solve [eapply (ctab_sh_sep LFIX6a DFIX6a S cp i 3 _ sp 240); ct0fin] ].

(** the code tables lie apart from the frame (the state block, or the fixed tables in .rodata below the stack) *)
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
                                                                                
(*      (           ): ob_vb in two parts; sh_sep (ShadowSym) with its lias over the two range facts alone first,
   then sh_sep itself (sh_sepq) *)
Local Ltac sh_sepf :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); clear - Ha; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); clear - Ha Hb; lia
              end ]
  end.
(* k70: the shadowed address may need context bounds (I0 + fin in the input range): a middle try that takes only a range
   whose base occurs in the address, checks the two frame-bound premises over the range facts first, and runs the
   membership lia with the context's disjunctions cleared *)
Local Ltac clear_dj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac sh_sepg :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n a n x b c Ha Ha); [ | clear - Ha; lia | clear - Ha; lia ]; clear_dj; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => lazymatch x with context [a] => idtac end;
                  apply (sh_apart_sub' a n b' m' x b c Ha Hb); [ | clear - Ha Hb; lia | clear - Ha Hb; lia ]; clear_dj; lia
              end ]
  end.
Local Ltac sh_sepq := first [ sh_sepf | sh_sepg | sh_sep ].
(*      (           ): the store-region / value-bound / side-condition assertions after one context cut (Z arithmetic
   and rng facts only), the plain closer as the fallback *)
Local Ltac ob_isZ T :=
  lazymatch T with
  | ?A /\ ?B => ob_isZ A; ob_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | rng _ _ _ => idtac
  end.
Local Ltac ob_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif ob_isZ T then fail else clear H
         end.
(*      (           ): keep only the Prop hypotheses that mention one of three terms (for a nia whose facts are
   about those terms alone); a hypothesis another one depends on stays *)
Local Ltac keep_on3 a b c :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end;
             lazymatch T with
             | context [a] => fail
             | context [b] => fail
             | context [c] => fail
             | _ => clear H
             end
         end.
Local Ltac obK_sok := first [ solve [ ob_keep; obF_sok ] | obF_sok ].
Local Ltac obK_vb := first [ solve [ ob_keep; obF_vb ] | obF_vb ].
Local Ltac obK_sc := first [ solve [ ob_keep; obF_sc ] | obF_sc ].
Lemma lc_frame_sep : LC + 4 * LCN <= sp \/ sp + 240 <= LC.
Proof.
  pose proof (ifp_r_lencode C) as Hr. pose proof (ifp_RO C) as HRO. pose proof (ifp_sp C) as Hsp. pose proof Hd_spS as Hd.
  unfold sep in Hd. revert Hr. generalize (is_lencode s) as cp. intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *; lia.
Qed.
Lemma dc_frame_sep : DC + 4 * DCN <= sp \/ sp + 240 <= DC.
Proof.
  pose proof (ifp_r_distcode C) as Hr. pose proof (ifp_RO C) as HRO. pose proof (ifp_sp C) as Hsp. pose proof Hd_spS as Hd.
  unfold sep in Hd. revert Hr. generalize (is_distcode s) as cp. intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *; lia.
Qed.
Lemma shadow_of_lt63 : forall x, 0 <= x < 2 ^ 63 -> 0 <= shadow_of x < 2 ^ 63.
Proof. intros x Hx. rewrite shadow_of_div. change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia. Qed.

(** the frame side of a spill *)
Lemma fcells_store_freeA : forall SV m o bs,
  fcells s6a_segs sp m SV -> SVok SV -> 0 <= o -> o + Z.of_nat (length bs) <= 240 ->
  (forall e, In e SV -> let '(o', w', _) := e in o' + Z.of_nat w' <= o \/ o + Z.of_nat (length bs) <= o') ->
  fcells s6a_segs sp (wbytes m (zw (sp + o)) bs) SV.
Proof.
  induction SV as [|[[o' w'] v'] SV IH]; intros m o bs HS HSV Ho1 Ho2 Hfr; [apply fcells_nil|].
  apply fcells_cons_inv in HS as [Hc HS]. apply fcells_cons.
  - pose proof (HSV (o', w', v') (or_introl eq_refl)) as Hb. pose proof (Hfr (o', w', v') (or_introl eq_refl)) as Hd. cbn in Hb, Hd.
    apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia].
  - apply IH; [exact HS | intros e He; exact (HSV e (or_intror He)) | lia | lia | intros e He; exact (Hfr e (or_intror He))].
Qed.

Lemma MEMI_spillA : forall SV m ob o v,
  MEMIa SV m ob -> sv_free SV o 8 -> 0 <= o -> o + 8 <= 240 ->
  MEMIa ((o, 8%nat, v) :: SV) (wbytes m (zw (sp + o)) (Z_to_le_bytes 8 v)) ob.
Proof.
  ltac2:(KReplay.run1z (kr_t_Iff3 ()) [] "#$JPp%1p%2p%3p'2g0000S10g000PS11Q11g0010S12g001NS13O2S14Q12O2S15O!sE$mS16g002PS17g002nS18Q!s%1g003SS19O1O1S1:O1S1;!s2%<O1S1=O1S1>!st$48Q16Q17Q!sG'?O1pB1000g004ZQ12Q!t[$5hS1@g007?S1Ap,3memp,2spg008SS1B!sL%9ep,1cO1O2S1Cp,2ZPp,1Sp,2P0f4f3f2O:g00;?S1Dg00;ZS1E!sr-!sN$Q!s_-g00<o!sA0O3S1Ff4O8Q!sh$>CS1GQ1A!sJ$f4f5O4!s?%?GS1Hf5O1!s5%@\S1IQ1Af4!so$g00A_S1JQ19!u{$B=S1Kg00B\S1LO1Q1Cg00C;S1MQ12f3O2O7!sn%DMS1N!v2$B!s@&!tb$!s8$!sF$gS1Og00ECS1Pf0O2S1Qg00EaS1Rf!u6$!x7$SQ1DQ1OQ1PQ!t1%5f1O3S1TO2Q1RQ1TQ1J!x:'=O1!w_%UO2O2!wa%i201ipB1120O2!s$%g00F=S1Vf6f3Q1K!s%:L!ss%!s$'S1WO1S1XO3!t\%f4O2Q!u7$GPS1Yf5!tV$;O1S1ZO2!tc-!yz&GmS1[Q!s%&9!sz'\!t//]O2Q1@Q!yJ0Q!y23g00HRS1^Q15g00I2S1_Q!{\$Q1_!s+$3f6Q1XO!xO$f9O3g00IRS1`f8g00JTS1aQ1Y!xs%6O2!xB$KXS1bQ1Xf5O2O3f7O:!vZ%!s+/f0Q!z?AQ1Ff6!z'$Q!y~-7f8!y~$Q1Hf8!yy$Q!yt%7!sg&!yo%!w8'Q1C!xU&6!y`&Q!y[/6!y[/!y048!y0%c!y0&cQ!xv/!xq1!tt28f9!tt+9!tt/8!ttB7!tt77!tt@9!tt%d!tt&d!tt<Q1Vf:f7Q!z2-8!z2$Q1Yf9Q!y}%!yJHQ!yE$Q!y@5:!y@%9O4f=O3Q1`f<Q!y6-:O2O1Q!y1%9!y1$;!y1;!vj,:f;!vj+<!vj/;!vjB:!vj7:!vj@<!vj%e!vj&e!vj>!t^$=!t^/<!t^B;!t^7;!t^@=!t^%f!t^&f!t^:Q1Vf>f;!xH/<!xH+=!xHh>!xH%=O4fA!xH%@!xH/>!xH-=!xH$?!xH;Hf?!vT/?!vTB>!vT7>!vT@@!vT%g!vT&g!vT<!tR'@!tRB?!tR7?!tR@A!tR%h!tR&h!tR8Q1VfBf?!w~/@!w~+A!w~hB!w~%AO4fE!w~%D!w~/B!w~-A!w~$C!w~;!vH$B!vHBA!vH7B!vH@D!vH%i!vH&i!vH:!sy1C!sy@E!sy%j!sy&j!sy6Q1VfFfC!wA/D!wA+E!wAhF!wA%EO4fI!wA%H!wA/F!wA-E!wA$G!wA;!uo-E!uo@H!uo%k!uo&k!uo:I!tj%!uo'G!uo+H!uo,g00LUS1l!#=<DQ1`fK!uP/IO2S1m!uS+HO2S1nO3S1o!#=e2Q1o!v]<I!v]%HO4fLO3S1pO4S1q!#6w$Q1pO1S1r!}y+Q1o!zXBJO2S1sO7S1t!yc3J!vr&S1u!vu9L!vu%v!vu&v!vu6S1wO2S1xO2S1yO2S1z!va$M0Q1Ag00NJS1{g00O^S1|g00Q2S1}g00RHS1~g00S^S20!w-1rap,1sp,1cp,1r!z2/I0!ub$p,2WBp,3RNGp,1C!vg$1!u7$2O2S21!vi'2!w{'O4g00U5S22Q21O1O3fK!w+$fHfDg00UUS23!#E?&!#L,$24g00V=S25p,1sO1O2S26!uz$PQ24O2S27!vG&!sH,!sE%g00WYS28Q24!sB-S29!vU'S2!{S&S2;!sj'!sx$<g00X6S2=g00XRS2>!si/f1O3pB0000i212HapB0121S2?Q2<Q2=!so'9!wc01S2@g00Y6S2A!zr%ZO2S2B!sT%p,1S!{g&P!s@&C!s4%g00YgS2D!sZ+!s|-!u/$EQ23Q24!vR$!#HW$\O1S2FO1S2GO1S2HO2S2IQ!vD,H!v>'Q!v9&!sH$J!v3,K!s/'L!uH&!uv&H!up,!uj'M!uj1J!uj3N!tl-<O1S2OO2S2P!t\-O!t\3!sH$Q!t\,R!s/'S!t\1O!t\5T!t\1Q!t\3U!t\%g00ZGS2V!y$,W!t_-V!y[1!te'!sT-X!tk,Y!s/'Z!tk1V!yA3!tq'[!tq1X!tq3\!tq+[bS2]!tC,^!tq-]!tq9!sT-_!tq,`!s/'a!tq1]!tq;b!tq1_!tq3c!xB-=O1S2dO2S2e!tn-d!th3!sH$f!tb,g!s/'h!tb1d!t\5i!t\1f!t\3j!t\,!{[%kO2S2l!t\-k!t\3!sH$m!t\,n!s/'o!t\1k!t\5p!t\1m!t\3qQ2Ap,2Z!}|'r!~>'2ZPO2Q!~4'Q2D!sL,!~03sf2g00]:S2tg00]Tg00^:!s[$4O2O2Q27eS2uO1S2vQ2nf5Q!s3%wQ2gf8!s3&xQ2`f;!s3&yQ2Yf>!s3&zQ2RfA!s3&{Q2KfE!s3&|Q2:Q12Q22g00^[S2}O1Q10Q2}O1g00_GS2~Q12f1O2S30g00_eS31Q1!#Sv$`CS32g00`gS33!s;'aRS34g00b1S35Q35g00bQS36g00c1S37Q!sQ&Q34Q!sG$Q!sB%US38!#\@$d@S39Q12Q1PO2S3:g00dcS3;g00eJS3<!sA$9O2S3=O4g00emS3>O7S3?g00fMS3@Q35O1Q3?O8g00fo!tA,6O2S3Ag00gQf0f2Q!w5$hCS3Bg00hcS3CO2Q1NQ!s6$iCf0f2O2Q3CO3dg00io!td%f1O3O4S3Di224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yp$5!sr$Q!y3%!w#%E!yo-5f0fafIO2i267__arith!sl$6i277__sat80!s7$7i28!s7%77!s7$8i29!s7&5!s7$9i2:!s7&3!s7$:i2;!s7&1!s7$;i2<!s7%69!s7$<i2=!s7&!s{%=i2>!s7&!s{%>i2?!s7&6!s7$?!sN'@!s=&8!s7$@!sv'A!t@&!u+%A!tF'B!s=&2!s7$B!tn'C!s=&4!s7$C!u>'D!s=&!tA%D!s+$8i2E!s=&!tA%Ei2F!s7&!uD%F!s+$7S3FQ26Q2;Q2?Q2@Q2BQ2EQ2IQ2LQ2MQ2NQ2PQ2SQ2TQ2UQ2WQ2ZQ2[Q2\Q2^Q2aQ2bQ2cQ2eQ2hQ2iQ2jQ2lQ2oQ2pQ2qQ2rQ2sQ!}W$Q!}P$Q!}I$Q!}B$Q!};$Q!}4$Q!},-Q!}$/Q30Q!|l&Q32!|77Q!|N9Q!|I'jNS3GQ12Q3=Q!|R&ZO2S3HO3Q3;!s9']O2S3IO4Q!|E%JQ!|@+JO8Q3AQ3!vw%!wY%!yI%4!zs-OQ1Yf0!#I&+S3K!s;&1!s;/L!{54HO!sy%!x+%!zl&!xI%!xf%!s+$;!s+$<!s+$=!s+$>!s+$?!s8-@!sJ-A!s\-B!sn-C!t$-!y@&!s+$E!s+$!y&&!u/&Ig00k1S3MQ1XO1S3N!u<&eS3OOKQ1lQ1qQ1zg00kQ!#Jd,!#FF&Lg00lZQ1AfKQ1m!s:$!z$~!z$V!s%6^Q2}g00mgg00nSS3P!yY%o<S3Q!sG$WO2Q!s<$Q!s7&!#gt%!s6+LO2O3O3g00oeO!{4+O3S3R!#9;+10QS3S!sl$!s+$!#9G$4O2f!s8'!s>/5O2f7g010oS3T!{N$O4f7!sI06O2f7Q!sD+O4O4f1!sq'!s<%f3!s62!sh17!sh5O4S3U!}3_Q3:!|p$!#:<$!#L8%2S3V!|u&!|r,!t&c!#kD'8!#kG+3WO1O2!~0+X!t<m8Q!t&2Y!t&o1[Q1:!u:$!t/,Z!t/bg011MS3[!t4':!t&-\!u3d[!wM-9!u-0]!t&a!#7A$JQ!#x#3!s%:[!s+'!x{+!s>+9!#rQ0!s$CS3^O2!w]$=!zk4!x:F!#9f'VO3S3_!si&O8!s$/!#9K@i2G4__x2!s4$Gi2H4__x3!s4$Hi2I4__x!sP%Ii2J4__x5!s4$Ji2K4__x6!s4$Ki2L4__x7!s4$LQ!#5H52Q3E!#BN%7O2S3`Q!s%%1R!s9+aQ3aQ1OQ3^!#q[$OQ1PQ1Yf7f8O2S3b!#I/0!s+D125!s+$G!s+$H!s+$I!s+$J!s+$K!s+$Lf0!#Vh'!#PV'!#Nl'!#Yt%ZPfa!#]~%p,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP!s,$sp0O!#<4$!#<j~!#<jR!#;i~!#;ie!#:e+Q!#8kb!|3%VQ!#Bh'I!#8fJ!#7rD!#78D!#6QD!#5oD!#55a!#3+'IO3Q3[g0124S3cQ!#5Q'24O2S3dQ17Q2GO1O3!#4:P!t-%_!w#,!t%%dQ1>!sq+!#4BN!#4:$!#42$!#4&$!#3z$!#3r$!#3j?LQ!#3`'!#3V%RQ1Yf6!#lG$2J!#3^%YQ3b!#GU$!#X0/!#3]~!#3]?H!#3]W1!#3]~!#3]Y!v|%1mQ3N!v|&eO7g012WfL!#hJ$nf@f<Q3Fg014=S3eQ13Q1X!s+$OQ1YfJQ3Mf0!#_U$]O2i2M1n!xb$MQ3Og014[Q1?Q1nO2S3fg015;!#n0&3gO6Q!sw05g016KS3hQ15f0fNO3Q11!#n4$p-0f1!#j\&3!s4$g016bS3i!#Mg'!tW'S3jfP!yQ'fPQ3Mf6O1O2f1O2O2i2N1pi2O2o'i2P2w'n200112N00012012O12Pi2Q1ei2R1z!sD&Q!sD'N1!#eJ&!yP$Q!ub%f2Q3fQ3gO6O9O9Q1lQ1rQ1yQ15Q!uD&!#pT;J!#pT$IO4fMO3O3Q3iQ1N!sR9K!sR%JO4f1O3!t%&1!vG42!vG1Q1D!#=e%3j!wk$O2i2S1oi2T1w!ut3S12TS3k!um7!#u?%!tg7L!tg%KO4f2O3g017<!sO9M!sO%LO4!sF$!u'-0Q!tD9!w#$Q!#W4~!#W4~!#W4'J!#8cC?!sH'g017X!sJ<J!#7D$!#V{D3K!xd$!#v#%f2!{x+2!#Vy+!#6L3!#V~$efLfMO!sx%!#4]~!#4]S!uC'M!uC+MQ!#W$'O2ef3f0O6i2U1!#:%$Uf0O1!|6&2fOO3f@!sI$2i2V2He!sJ$Vf0O1!z8$0!s#$2110!s3&!sF%!z@&1re!~7$tQ1xg018<Q1AQ1{Q1|Q1}Q1~Q!#xnbfKQ1s!#Xv&8Q3FQ!#YH'uQ1wf4f3!#T1&O4i2W3Ho!#J#$Wi2X3Ho!#d\$Xi2Y5Hfre!uT%Yi2Z2HB!s2$Zi2[2HL!s2$[f1f0O2!un+1012!uw&!vX%i2\2HC!s2$\!sR+1!sR;]3HS!vG%]!sSE^2HS!s2$^!sRE_2HF!s2$_!sRE`1v!s1$`!s+$Si2a2ob!s2$ai2b1m!s1$bi2c2!tz&co").
Qed.

Lemma MEMI_unspillA : forall SV e m ob, MEMIa (e :: SV) m ob -> MEMIa SV m ob.
Proof.
  intros SV [[o w] v] m ob (HF & HS & HSV & HC & HL & HB). apply fcells_cons_inv in HS as [_ HS].
  split; [exact HF|]. split; [exact HS|]. split; [intros e He; exact (HSV e (or_intror He))|].
  split; [exact HC|]. split; [exact HL | exact HB].
Qed.

Lemma MEMI_SVlen : forall SV m ob,
  MEMIa SV m ob -> sv_free SV 48 8 -> sv_free SV 56 8 ->
  MEMIa (SVlen ZP SV) (wbytes (wbytes m (zw (sp + 48)) (Z_to_le_bytes 8 (shadow_of (ZP + 32)))) (zw (sp + 56)) (Z_to_le_bytes 8 (ZP + 24))) ob.
Proof.
  intros SV m ob HM H48 H56. unfold SVlen.
  apply MEMI_spillA; [apply MEMI_spillA; [exact HM | exact H48 | lia | lia] | | lia | lia].
  intros e He. destruct He as [<-|He]; [cbn; lia | exact (H56 e He)].
Qed.

(** LEN: +0x3c4 .. +0x42c, the length base: the spills, the value's shadow check (shz0) and read, the extra bits
    (one input byte, with its shadow check, when bits < extra) *)
Lemma blk_LENa : forall SV m ob idx hold bits fin regs,
  KRa regs -> MEMIa SV m ob -> sv_free SV 48 8 -> sv_free SV 56 8 -> 0 <= idx < LCN ->
  getr regs 11 = zw (LC + 4 * idx) -> getr regs 13 = zw (code_op (code_at s (is_lencode s) idx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits -> getr regs 14 = zw (I0 + fin) ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> 0 <= fin <= IN ->
  (code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 <> 0 -> bits < code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 ->
     fin + 1 <= IN /\ code_op (code_at s (is_lencode s) idx) mod 2 ^ 4 <= bits + 8) ->
  let '(fin', hold', bits', len) := If6_3.len_step (ic_input c) fin hold bits (code_val (code_at s (is_lencode s) idx))
                                       (code_op (code_at s (is_lencode s) idx) mod 2 ^ 4) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom)
                               (mkst R ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m' s6a_rom)
   /\ KC R /\ MEMIa (SVlen ZP SV) m' ob
   /\ getr R 22 = zw hold' /\ getr R 23 = zw bits' /\ getr R 14 = zw (I0 + fin') /\ getr R 8 = zw len
   /\ (forall r, reg_in r [8; 10; 11; 13; 14; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob idx hold bits fin regs HK HM H48 H56 Hidx H11 H13 H22 H23 H14 Hbits Hhold Hfin Hpull.
  pose proof (lencode_cellsA C m (MEMI_FINV SV m ob HM)) as Htab.
  pose proof (MEMI_SVlen SV m ob HM H48 H56) as HM'.
  set (here := code_at s (is_lencode s) idx) in *. set (op := code_op here) in *.
  pose proof (code_op_range here) as Hop. pose proof (code_val_range here) as Hval.
  assert (He : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (2 ^ 4 - 1); apply land_ones_mod; lia).
  set (e := op mod 2 ^ 4) in *.
  assert (He16 : 0 <= e < 16) by (subst e; apply Z.mod_pos_bound; lia).
  pose proof (ctab_read_val s6a_segs m LC LCN (code_at s (is_lencode s)) idx (LC + 4 * idx + 2) Htab Hidx ltac:(lia)) as RDval.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) ltac:(lia)) as Hpe0.
  pose proof (Z.pow_le_mono_r 2 e 15 ltac:(lia) ltac:(lia)) as Hpe. change (2 ^ 15) with 32768 in Hpe.
  pose proof HK as HK'. kra_destr HK. unfold SHB in K9.
  pose proof (FINV_map_sp _ m (MEMI_FINV SV m ob HM)) as WF.
  pose proof lc_frame_sep as Hlcf. pose proof Hd_spI as HdspI. unfold sep in HdspI.
  pose proof (shadow_of_lt63 (ZP + 32) ltac:(lia)) as Hsh32. pose proof Hinp_b as Hinb.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  shf SV m ob HM. clear_layout. clear HM.
  unfold If6_3.len_step.
  destruct (Z.eqb_spec e 0) as [He0|He0].
  - symexF_open s6a_segs fastCa 20%nat [false; true] [RVal (ELit 0); RVal (EVar 39%nat)]
      [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
       (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880)]
      [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
       (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63)] NoRegions
      [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
    all: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    6: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    4: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    3: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    2: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    1: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    all: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    all: try side.
    all: try (rewrite (Z.mod_small _ (2 ^ 64)) by lia).
    all: try ct0 (is_lencode s) idx.
    all: try ctsep (is_lencode s) idx.
    all: try (rewrite ?He; lia).
    all: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-0" G end.
    exists R. eexists. split; [exact Hms|].
    split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|].
    split; [exact HM'|].
    symex_reg HR (8%bv : reg) as A8.
    split; [rewrite (Hfr 22%bv eq_refl); exact H22|]. split; [rewrite (Hfr 23%bv eq_refl); exact H23|].
    split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite A8; reflexivity|].
    split; [fr_weak Hfr|]. lia.
  - destruct (Z.ltb_spec bits e) as [Hlt|Hge].
    + destruct (Hpull He0 Hlt) as [Hin1 Hle8].
      specialize (ShI ltac:(lia)).
      assert (HIb : I0 + IN <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_I; lia).
      destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01].
      pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 15) with 32768 in Hpb.
      assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
        by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
      set (h1 := hold + arr_get (ic_input c) fin * 2 ^ bits) in *.
      assert (Eh1 : h1 = hold + arr_get (ic_input c) fin * 2 ^ bits) by reflexivity.
      assert (Hh1 : 0 <= h1 < 2 ^ (bits + 8)).
      { subst h1. pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)). rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
        first [ solve [ keep_on3 hold bits (arr_get (ic_input c) fin); nia ] | nia ]. }
      pose proof (Z.pow_le_mono_r 2 (bits + 8) 23 ltac:(lia) ltac:(lia)) as Hpb8. change (2 ^ 23) with 8388608 in Hpb8.
      assert (Hmask : Z.land h1 (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h1 mod 2 ^ e) by (rewrite Z.land_comm; apply negmask_land; lia).
      assert (ZS : zalu ALU_SRL h1 e = h1 / 2 ^ e) by (apply zalu_srl_small; lia).
      destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k & Hk & Ha & RK).
      destruct (Z.eqb_spec k 0) as [E|E];
        [ pose proof I as SL | pose proof (addr_slow1 (I0 + fin) k ltac:(lia) Ha E) as SL ];
        [ symexF_open s6a_segs fastCa 30%nat [false; false; false; false] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
            [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
             (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
            [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
             (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 8); (44%nat, 256)] NoRegions
            [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp; k; arr_get (ic_input c) fin] NoVals F0 F0' RNG
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms
        | symexF_open s6a_segs fastCa 30%nat [false; false; false; true; true] [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 43%nat); RVal (EVar 44%nat)]
            [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
             (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
            [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 32768); (36%nat, 16); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
             (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63); (43%nat, 8); (44%nat, 256)] NoRegions
            [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp; k; arr_get (ic_input c) fin] NoVals F0 F0' RNG
            (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms ].
      14: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      12: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      11: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      10: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      9: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      8: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      7: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      5: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      4: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      3: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      2: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      1: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      11: try (lazymatch goal with |- rg_goals _ _ _ _ => cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end end).
      17: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      16: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      15: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      14: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      13: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      12: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      11: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      10: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      9: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      8: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      7: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      6: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end end).
      11: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      10: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      9: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      8: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      7: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      6: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      5: try (try (split; [lia|]); try (split; [lia|]); symex_auto).
      4: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      3: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      2: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      1: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      12: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      11: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      9: try (lazymatch goal with |- vb_goals _ _ => cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I end).
      34: try (symex_auto).
      33: try (symex_auto).
      32: try (symex_auto).
      31: try (symex_auto).
      30: try (symex_auto).
      29: try (symex_auto).
      28: try (symex_auto).
      27: try (symex_auto).
      26: try (symex_auto).
      25: try (symex_auto).
      24: try (symex_auto).
      23: try (symex_auto).
      22: try (symex_auto).
      21: try (symex_auto).
      20: try (symex_auto).
      19: try (symex_auto).
      18: try (symex_auto).
      17: try (symex_auto).
      16: try (symex_auto).
      15: try (symex_auto).
      14: try (symex_auto).
      13: try (symex_auto).
      12: try (symex_auto).
      11: try (symex_auto).
      10: try (symex_auto).
      9: try (symex_auto).
      8: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      7: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      6: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      3: try (lazymatch goal with |- vb_goals _ _ => cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I end).
      28: try (symex_auto).
      27: try (symex_auto).
      26: try (symex_auto).
      25: try (symex_auto).
      24: try (symex_auto).
      23: try (symex_auto).
      22: try (symex_auto).
      21: try (symex_auto).
      20: try (symex_auto).
      19: try (symex_auto).
      18: try (symex_auto).
      17: try (symex_auto).
      16: try (symex_auto).
      15: try (symex_auto).
      14: try (symex_auto).
      13: try (symex_auto).
      12: try (symex_auto).
      11: try (symex_auto).
      10: try (symex_auto).
      9: try (symex_auto).
      8: try (symex_auto).
      7: try (symex_auto).
      6: try (symex_auto).
      5: try (symex_auto).
      4: try (symex_auto).
      3: try (symex_auto).
      2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      7: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      6: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      5: try (lazymatch goal with |- scs_denot _ _ _ _ => unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn end).
      17: try (symex_auto).
      16: try (symex_auto).
      15: try (symex_auto).
      14: try (symex_auto).
      13: try (symex_auto).
      12: try (symex_auto).
      11: try (symex_auto).
      10: try (symex_auto).
      9: try (symex_auto).
      8: try (symex_auto).
      7: try (symex_auto).
      6: try (symex_auto).
      5: try (symex_auto).
      4: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      3: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      2: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      1: try (lazymatch goal with |- scs_denot _ _ _ _ => unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn end).
      12: try (symex_auto).
      11: try (symex_auto).
      10: try (symex_auto).
      9: try (symex_auto).
      8: try (symex_auto).
      7: try (symex_auto).
      6: try (symex_auto).
      5: try (symex_auto).
      4: try (symex_auto).
      3: try (symex_auto).
      2: try (symex_auto).
      1: try (symex_auto).
      12: try side.
      11: try side.
      10: try side.
      9: try side.
      8: try side.
      7: try side.
      6: try side.
      5: try side.
      4: try side.
      3: try side.
      2: try side.
      1: try side.
      all: try (rewrite (Z.mod_small _ (2 ^ 64)) by lia).
      12: try ct0 (is_lencode s) idx.
      11: try ct0 (is_lencode s) idx.
      10: try ct0 (is_lencode s) idx.
      9: try ct0 (is_lencode s) idx.
      8: try ct0 (is_lencode s) idx.
      7: try ct0 (is_lencode s) idx.
      6: try ct0 (is_lencode s) idx.
      5: try ct0 (is_lencode s) idx.
      4: try ct0 (is_lencode s) idx.
      3: try ct0 (is_lencode s) idx.
      2: try ct0 (is_lencode s) idx.
      1: try ct0 (is_lencode s) idx.
      10: try ctsep (is_lencode s) idx.
      9: try ctsep (is_lencode s) idx.
      8: try ctsep (is_lencode s) idx.
      7: try ctsep (is_lencode s) idx.
      6: try ctsep (is_lencode s) idx.
      5: try ctsep (is_lencode s) idx.
      4: try ctsep (is_lencode s) idx.
      3: try ctsep (is_lencode s) idx.
      2: try ctsep (is_lencode s) idx.
      1: try ctsep (is_lencode s) idx.
      8: try sh_sepq.
      7: try sh_sepq.
      6: try sh_sepq.
      5: try sh_sepq.
      4: try sh_sepq.
      3: try sh_sepq.
      2: try sh_sepq.
      1: try sh_sepq.
      6: try (rewrite ?He; lia).
      5: try (rewrite ?He; lia).
      4: try (rewrite ?He; lia).
      3: try (rewrite ?He; lia).
      2: try (rewrite ?He; lia).
      1: try (rewrite ?He; lia).
      6: try (rewrite ?Z.mod_small by lia; lia).
      5: try (rewrite ?Z.mod_small by lia; lia).
      4: try (rewrite ?Z.mod_small by lia; lia).
      3: try (rewrite ?Z.mod_small by lia; lia).
      2: try (rewrite ?Z.mod_small by lia; lia).
      1: try (rewrite ?Z.mod_small by lia; lia).
      6: guards.
      5: guards.
      4: guards.
      3: guards.
      2: guards.
      1: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-lt" G end.
      all: exists R; eexists; split; [exact Hms|].
      all: split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|].
      all: split; [exact HM'|].
      all: symex_reg HR (8%bv : reg) as A8; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23;
           symex_reg HR (14%bv : reg) as A14.
      2: split; [rewrite A22; rewrite ?Z0;
                   first [ (first [ rewrite zalu_srl_small by lia | rewrite zalu_srl_small by (subst h1; nia) ]); f_equal; f_equal; lia ] |].
      1: split; [rewrite A22; rewrite ?Z0;
                   first [ (first [ rewrite zalu_srl_small by lia | rewrite zalu_srl_small by (subst h1; nia) ]); f_equal; f_equal; lia ] |].
      all: split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
      all: split; [rewrite A14; f_equal; lia|].
      2: split; [rewrite A8; rewrite ?Z0;
                   first [ (first [ rewrite land_negmask by lia | rewrite land_negmask by (subst h1; nia) ]); f_equal; f_equal; f_equal; lia
                         | (first [ rewrite land_negmask by lia | rewrite land_negmask by (subst h1; nia) ]); f_equal; f_equal; lia ] |].
      1: split; [rewrite A8; rewrite ?Z0;
                   first [ (first [ rewrite land_negmask by lia | rewrite land_negmask by (subst h1; nia) ]); f_equal; f_equal; f_equal; lia
                         | (first [ rewrite land_negmask by lia | rewrite land_negmask by (subst h1; nia) ]); f_equal; f_equal; lia ] |].
      all: split; [fr_weak Hfr|].
      all: split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia.
    + assert (Hmask : Z.land hold (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = hold mod 2 ^ e) by (rewrite Z.land_comm; apply negmask_land; lia).
      assert (ZS : zalu ALU_SRL hold e = hold / 2 ^ e) by (apply zalu_srl_small; lia).
      pose proof (Z.mod_pos_bound hold (2 ^ e) Hpe0) as Hhm.
      symexF_open s6a_segs fastCa 20%nat [false; false; true] [RVal (ELit 0); RVal (EVar 39%nat)]
        [(25, EVar 32%nat); (11, EAdd (EVar 32%nat) (EMul (ELit 4) (EVar 33%nat))); (13, EVar 34%nat); (22, EVar 35%nat); (23, EVar 36%nat);
         (14, EAdd (EVar 37%nat) (EVar 38%nat)); (8, EVar 40%nat); (29, EVar 41%nat); (2, EVar 42%nat); (9, ELit 2147450880); (5, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^61); (34%nat, 256); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^63); (38%nat, 2^63); (39%nat, 65536);
         (40%nat, 2^63); (41%nat, 2^63); (42%nat, 2^63)] NoRegions
        [LC; idx; op; hold; bits; I0; fin; code_val here; shadow_of (ZP + 32); ZP + 24; sp] NoVals F0 F0' RNG
        (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x3c4)) : word) m s6a_rom) R HR Hfr Hms.
      all: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
      6: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      4: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      3: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      2: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      1: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
      all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
      5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      3: try (lazymatch goal with |- vb_goals _ _ => obK_vb end).
      2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
      all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
      all: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
      all: try side.
      all: try (rewrite (Z.mod_small _ (2 ^ 64)) by lia).
      all: try ct0 (is_lencode s) idx.
      all: try ctsep (is_lencode s) idx.
      all: try (rewrite ?He; lia).
      all: guards.
      all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LENA-LEFT-ge" G end.
      exists R. eexists. split; [exact Hms|].
      split; [eapply KCa_frame; [ | exact (KREGSa_KCa _ _ _ _ _ _ _ _ _ _ HK') | exact Hfr]; reflexivity|].
      split; [exact HM'|].
      symex_reg HR (8%bv : reg) as A8. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
      split; [rewrite A22;
              first [ rewrite zalu_srl_small by lia; f_equal; f_equal; lia ] |].
      split; [rewrite A23; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [rewrite (Hfr 14%bv eq_refl); exact H14|].
      split; [rewrite A8;
              first [ rewrite land_negmask by lia; f_equal; f_equal; f_equal; lia
                    | rewrite land_negmask by lia; f_equal; f_equal; lia ] |].
      split; [fr_weak Hfr|].
      split; [split; [apply Z.div_pos; lia | apply shiftr_lt_pow2; lia]|]; lia.
Qed.

(** DRF: +0x42c .. +0x47c, the refill before the distance code: the code of L0 at other addresses *)
Lemma blk_DRFa : forall SV m ob fin hold bits regs,
  KC regs -> MEMIa SV m ob ->
  getr regs 14 = zw (I0 + fin) -> getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= fin <= IN -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  (bits < 15 -> fin + 2 <= IN) ->
  let '(fin', hold', bits') := If6_2.refill2 (ic_input c) fin hold bits in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x47c)) : word) m s6a_rom)
    /\ KC R /\ getr R 14 = zw (I0 + fin') /\ getr R 22 = zw hold' /\ getr R 23 = zw bits'
    /\ (forall r, reg_in r [10; 11; 13; 14; 15; 22; 23]%bv = false -> getr R r = getr regs r)
    /\ 0 <= hold' < 2 ^ bits' /\ 0 <= bits' < 64 /\ 0 <= fin' <= IN.
Proof.
  intros SV m ob fin hold bits regs HK HM H14 H22 H23 Hfin Hbits Hhold Hin2.
  pose proof (MEMI_in C SV m ob HM) as Hin_m.
  pose proof (Z.pow_le_mono_r 2 bits 63 ltac:(lia) ltac:(lia)) as Hh63. change (2 ^ 63) with 9223372036854775808 in Hh63.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K9.
  pose proof Hinp_b as Hinb. unfold If6_2.refill2. clear_layout.
  destruct (Z.ltb_spec bits 15) as [Hb15|Hb15].
  - specialize (Hin2 Hb15).
    shf SV m ob HM. specialize (ShI ltac:(lia)). clear HM.
    assert (HIb : I0 + IN <= 2 ^ 60) by (unfold amem_rng, SHB, HIGHMEM_LO in Hrng_I; lia).
    pose proof (Z.pow_le_mono_r 2 bits 14 ltac:(lia) ltac:(lia)) as Hpb. change (2 ^ 14) with 16384 in Hpb.
    destruct (Hinb fin ltac:(lia)) as [Hv00 Hv01]. destruct (Hinb (fin + 1) ltac:(lia)) as [Hv10 Hv11].
    destruct (sh_byte s6a_segs m I0 IN (I0 + fin) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
    destruct (sh_byte s6a_segs m I0 IN (I0 + (fin + 1)) ShI ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
    replace (I0 + (fin + 1)) with (I0 + fin + 1) in RK2 by lia.
    destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
      [ pose proof I as SL1; pose proof I as SL2
      | pose proof I as SL1; pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) ltac:(replace (I0 + fin + 1) with (I0 + (fin + 1)) by lia; exact Ha2) E2) as SL2
      | pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1; pose proof I as SL2
      | pose proof (addr_slow1 (I0 + fin) k1 ltac:(lia) Ha1 E1) as SL1;
        pose proof (addr_slow1 (I0 + fin + 1) k2 ltac:(lia) ltac:(replace (I0 + fin + 1) with (I0 + (fin + 1)) by lia; exact Ha2) E2) as SL2 ];
      [ symexF_open s6a_segs fastCa 40%nat [false; false; false]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms
      | symexF_open s6a_segs fastCa 40%nat [false; false; true; true]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms
      | symexF_open s6a_segs fastCa 40%nat [false; true; true; false]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms
      | symexF_open s6a_segs fastCa 40%nat [false; true; true; true; true]
          [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
          [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat); (9, ELit 2147450880)]
          [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16384); (35%nat, 15); (36%nat, 8); (37%nat, 8); (38%nat, 256); (39%nat, 256)] NoRegions
          [I0; fin; hold; bits; k1; k2; arr_get (ic_input c) fin; arr_get (ic_input c) (fin + 1)] NoVals F0 F0' RNG
          (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms ].
    28: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    27: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    26: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    25: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    24: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    23: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    22: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    21: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    20: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    19: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    18: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    17: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    16: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    15: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    14: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    13: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    12: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    11: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    10: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    9: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    8: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    7: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    6: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    5: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    4: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    3: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    2: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    1: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    24: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    23: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    22: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    21: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    20: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    19: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    18: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    17: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    16: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    15: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    14: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    13: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    12: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    11: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    10: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    9: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    8: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    7: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    6: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    5: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    4: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    3: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    2: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    1: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    24: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    23: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    22: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    21: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    20: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    19: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    18: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    17: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    16: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    15: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    14: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    13: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    12: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    11: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    10: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    9: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    8: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    7: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    6: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    5: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    4: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    3: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    2: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    1: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    16: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    15: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    14: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    13: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    12: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    11: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    10: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    9: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    8: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    7: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    6: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    5: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    4: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    3: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    2: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    1: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    all: try side.
    all: try (rewrite ?Z.mod_small by lia; lia).
    12: guards.
    11: guards.
    10: guards.
    9: guards.
    8: guards.
    7: guards.
    6: guards.
    5: guards.
    4: guards.
    3: guards.
    2: guards.
    1: guards.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "DRFA-LEFT" G end.
    all: assert (Z0 : zalu ALU_SLL (arr_get (ic_input c) fin) bits = arr_get (ic_input c) fin * 2 ^ bits)
           by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    all: assert (Z1 : zalu ALU_SLL (arr_get (ic_input c) (fin + 1)) (bits + 8) = arr_get (ic_input c) (fin + 1) * 2 ^ (bits + 8))
           by (apply zalu_sll_small; [lia|lia|]; apply byte_shl_lt64a; lia).
    all: exists R; split; [exact Hms|].
    all: split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    all: symex_reg HR (14%bv : reg) as A14; symex_reg HR (22%bv : reg) as A22; symex_reg HR (23%bv : reg) as A23.
    all: split; [rewrite A14; f_equal; lia|].
    all: split; [rewrite A22, Z0, Z1; f_equal; lia|].
    all: split; [rewrite A23; f_equal; apply If6_2.lor_16; lia|].
    all: split; [fr_weak Hfr|].
    all: pose proof (pull2_lt hold bits (arr_get (ic_input c) fin) (arr_get (ic_input c) (fin + 1)) Hhold ltac:(lia) ltac:(lia) ltac:(lia)).
    4: pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia.
    3: pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia.
    2: pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia.
    1: pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia)); nia.
  - clear HM.
    symexF_open s6a_segs fastCa 20%nat [true] NoReads
      [(14, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EVar 34%nat); (23, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64)] NoRegions
      [I0; fin; hold; bits] NoVals F0 F0' RNG
      (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x42c)) : word) m s6a_rom) R HR Hfr Hms.
    all: try (lazymatch goal with |- accs_ok _ _ _ => obF_acc end).
    all: try (lazymatch goal with |- rg_goals _ _ _ _ => obF_sok end).
    all: try (lazymatch goal with |- fb_goals _ _ => obF_fb end).
    all: try (lazymatch goal with |- vb_goals _ _ => obF_vb end).
    all: try (lazymatch goal with |- pins_ok _ _ _ => obF_pins end).
    all: try (lazymatch goal with |- scs_denot _ _ _ _ => obF_sc end).
    all: try side.
    exists R. split; [exact Hms|].
    split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 14%bv eq_refl); exact H14|]. split; [rewrite (Hfr 22%bv eq_refl); exact H22|].
    split; [rewrite (Hfr 23%bv eq_refl); exact H23|]. split; [fr_weak Hfr|]. lia.
Qed.

(** DLK: +0x47c .. +0x4b4, the distance-code entry: dmask from 80(sp), the index, both entry bytes' shadow checks
    (shz0), the bits byte *)
Lemma blk_DLKa : forall SV m ob hold bits didx regs,
  KC regs -> MEMIa SV m ob -> In (80, 8%nat, x_dmask X) SV ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits -> 0 <= bits < 64 -> 0 <= hold < 2 ^ bits ->
  didx = Z.land hold (x_dmask X) -> didx < DCN ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x47c)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
   /\ KC R /\ getr R 11 = zw (DC + 4 * didx) /\ getr R 10 = zw (code_bits (code_at s (is_distcode s) didx))
   /\ (forall r, reg_in r [6; 10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Iff3 ()) [] "#/ybp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2S14Q12O2S15O!sE$mS16g002PS17g002nS18Q!s%1g003SS19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@g0048S1AQ16Q17Q1;!s\%BO1pB1000g004ZQ12!s%%g019UQ!tH$GmS1C!t?$!t7&DO1S1EQ1@O2S1Fg01:AS1Gp,2spp,2ZPp,1Sp,2I0p,2P0g01;Pp,1sp,1cp,1rO3S1Hg00ZGS1Ip,1sO1g01<YS1Jg00NJS1Kg00O^S1Lp,1Sg01=f!sM%O4S1MQ1JQ1KQ!sC+?AS1N!sF,Of0O:S1Pg005hg007?S1Qp,3mem!tp$g008SS1R!uZ$09ep,1cO1O2S!u&$!u3+P0f7f6f5O:g016KQ15g00I2S1TQ!wo$Q1T!s+$3g00A_S1U!wa1!vA$VO1S1WO1S1X!vW%Yg00B=S1ZQ!s%7g00B\S1[!sR%\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO4g01@]Q1HO1S1cO4f8O3g00DMS1dQ1@g01B4S1ef3g01C5S1fQ1EQ!tu&C!to&gO1S1hO1S1ig01CXS1jg01D4S1k!sT$iO2dO3O2g00JTS1lf6O1O3Q!t/$Q1ef4Q!s},CQ!su%mO1S1nQ1jQ!sk&n!sk&Q!sf'g00;?S1og00DgS1pg00ECS1qf7!t8$EaS1rf7!s{$!z}$sO2O2Q1oQ1pQ1qf9O2S1tQ1rf9g00WYS1u!uN'!z^&vf8O2!s[%dQ12f8g01DWS1wf:Q1cO2O3!sd&1E5Q!yR+1S1xO2g01F@!yE-p,2ra!z|/!{H6p,2WBp,3RNGp,1Cf>g01G[Q!z50!se%!yv0?f>f=f7O;O?g00@\Q1Qf>Q1O!uD$!~'$yQ1^Q1xg01I1S1zp,1s!t~,2S1{O7g01JI!t9$2spf?f@Q1YQ1bQ1cg01KQ!tSD@!tU$8O;f7O9g01LhQ1Qf?g00GPS1|!s]$Q1YO2S1}!s~%O5g014=S1~!{g$wf>!vs$!s3$!wg$0O2S20i204didxpB0120Q!sT$g01MjS21Q1uQ1vg00V=S22!uF+23!uq$9O1!su-Q1wf?f0O2O2i211z!sv$1!#4V%20!y-+Q1wf2Q!t&'f!sv$4!sv,O2S25O2S26Q1rQ25Q24O!t0-3!s`,!yN$!s],!y%$NGf2f1f0O3f1n20010!s#$12!s-%0pB0000i221n!tn$2i231h!s1$3!ty,26!#6h$pB1122!s+$3f0f?Q!uz'g00UUS27Q1vQ!v6/8Q1r!tw$vO2S29!u,&!sH,!sE&23O2!t0%S2:!s/';!u['!sb$<g00X6S2=g00XRS2>!t9/f1O3!u@'42Ha!u6$4S2?Q2<Q2=!tE'!t4+!u8$4S2@g00Y6S2Ap,1S!vZ$;O1S2BO2S2C!s\%p,1S!w6+!s@%D!s4%g00YgS2E!sb$2BO2!t+-!u7$FQ!v/%!#3k%!s%/!~N%2GO1S2HO1S2IO1S2JO1S2KO2S2LQ!vK,K!vE+!xU$!s7$S2M!vP,N!s/'O!ue&!v;&K!v5,!v/'P!v/1M!v/3Q!u%-=O1S2RO2S2S!t\-R!t\3!sH$T!t\,U!s/'V!t\1R!t\5W!t\1T!t\3X!t\%fEO2S2Y!tS+fF!tR1fG!wB5Z!tK/fH!tJ5[!tJ0!sn%H!sn0!sM$\!v/'I!{;,]!v,,!s=,!v30!sT/^!v9,_!s/'`!v90!sT'!ts5a!v?1^!tl3b!tl%g00[bS2c!tC,d!wx-c!tq8!sT/e!tq,f!s/'g!x+1c!tq;h!tq1e!tq3i!v_'sO2S2j!vY-s!vS3!sH$k!tZ,l!s/'m!vM1s!tT5n!tT1k!tT3o!{>,!|y%pO2S2q!vD-p!v>3!sH$r!t\,s!s/'t!v81p!t\5u!t\1r!t\3vQ2Ap,2ZP!#3W%w!sP%!s9$O2Q!#3g&Q2E!sL,!{G3xf2g00]:S2yg00]TS2zg00^:S2{Q!#63%O2Q29eS2|O1S2}Q2sf5Q!s3%~Q2lf8!s3%30Q2ff;!s3&1Q2_f>!s3&!#;^&T!|~2U!t],S33fA!sU&4Q2UfD!s3&5Q2NfH!s3&6Q2:!#F5$U5S37g00^[S38O1Q10Q38O1g00_GS39Q12f1O2S3:g00_eS3;Q12!sE$`CS3<g00`gS3=!s;'aRS3>g00b1S3?Q3?g00bQS3@g00c1S3AQ!sQ&Q3>Q!sG$Q!sB%US3B!t^%d@S3CQ12Q1qO2S3Dg00dcS3Eg00eJS3F!sA$9O2S3GO4g00emS3HO7S3Ig00fMS3JQ3?O1Q3IO8g00fo!tA,@O2S3Kg00gQf0f2Q!wo$hCS3Lg00hcS3MO2S3NQ1dQ!s9$iCf0f2O2Q3MO3dg00io!tg%f1O3O4S3Oi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!zU$8!#?\&!x@$!w&$P!zT-8f0!#<<'p,:Hdistbits0O2i297__arith!s~$9i2:7__sat98!s7$:i2;!s7&5!s7$;i2<!s7&3!s7$<i2=!s7&1!s7$=i2>!s7%89!s7$>i2?!s7&7!s7$?i2@!s7&!s{%@i2A!s7&!s{%Ai2B!s7&!s{%Bi2C!s7&2!s7$C!sN'D!s=&4!s7$D!sv'E!s=&6!s7$E!tF'F!s=&!uT%F!tn'G!u8&0!s7$G!u>'H!s=&!tA%H!s+$<i2I!s=&!tA%I!s+$;i2J!s=&!tA%Ji2K!s7&!ul%K!s+$:O3i2L1!sr%LQ1cp,9Hdmask_eqO6f<f3O6!x8&<O2S3Qg01OVQ1QfAQ1OQ1xQ1{f=Q1|!s%$Og01PdS3RQ1wf?!#Fr%!#6q$vO2S3SO!#Dh/f2Q28Q2;Q2?Q2@Q2CQ2FQ2LQ2OQ2PQ2QQ2SQ2VQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2`Q2aQ2bQ2dQ2gQ2hQ2iQ2jQ2mQ2nQ2oQ2qQ2tQ2uQ2vQ2wQ2xQ2}Q2sQ2~Q2lQ30Q2fQ31Q2_Q32Q33Q34Q2UQ35Q2NQ!#3M&Q12Q37Q!#3F010QS3T!sA$9Q12f2O2f!s=$oS3U!}H$O4Q!#3U%Q3<!~x7Q3IQ!~-+!sH:!#3Y7Q3B!tG$Gg011MS3VQ!#3?%!#O@%2S3WO4Q!#3?$X!t2'g017XS3Y!tY<XO7O8O8Q3KQ3O!xz$!{p%!yR%7!~5%i2M4__x2!s4$MS3Z!#K#,rf1f!#Q8/2O2S3[Q1rf2f3!#9J2!~f%!s+$MS3\f0Q1xfXfKfNO!{'%!}`%:!{1%!{N%!{k%!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s8-D!sJ-E!s\-F!sn-G!t$-!|b&!s+$!|W&!s+$J!s+$!|A&!zrC7!{V,]Q29Q2<!#:q%3S!#:j+^!s/'_!#?X0v!#=z33`!#=z/!sk,!#=z%3a!|517!#E~%S3b!#FF+H!#<F1I!#=}33c!#FF/J!tV5d!#FF5J!#FF33e!}Tu!u:%V!u:2W!#>Z-f!}v,3^fG!#>L%gQ2NfK!s3&hQ2:p-0!zt&!s%7g00HRS3iQ38g01QAS3jg00o<S3k!sG$[O2S3lg00mgS3mg00nSS3n!}G$lg01QmS3o!#Tq$RVS3p!s1%S7S3q!}T+rQ!sr&bO2S3sO3S3tO3g00oeS3uO2O2Q!tN$Q3jQ3lQ3mQ!t/'Q3sO3Q!sJ'!#4C$O3O3S3v!#4J&Q!#4E%!s+5!#4F$f9!#4a%7O2S3wO4S3xf9Q!#4{-6O2S3yf9!sY'O4S3zO4f!sF'5O2S3{O4f1!t5F8O2S3|O4f4!su,f3!sS5!si/!s_$9O2S3}!tT1~!s5/!s$%S40!#6gC!#6E?!#6:$!#S+%2S41g01SUS42Q!#6E+43!#7QCY!tIVDQ3E!tO-!s%%:O1S44O1S45!t_%6!tT&g01T<S47!sx7f;O6S48O7S49!#9L`!tb28!#d7&!#VB$4!tl$;O1S4<O2!v=+=!tBm8Q!t,%>!t,-?!t,mW!s}-@!s}d!#<i&4:!s}-A!s}l1D!s}-B!s},!sf>g00jNS4C!td$!s+$3Gg01T`S4D!s4$Wg0124S4E!s4$!#KS$vO2S4FQ17!#gD+O3S4GO3O3S4H!sM'!#C9&S4IO3S4JQ4!t2'!t8'Q!t3&!sV%yO2S4KQ4!#4Q$4LQ4IO3!uF&O8!s$/!#?[@!#?S$i2N4__x3!s4$Ni2O4__x4!s4$Oi2P4__x5!s4$Pi2Q4__x6!s4$Qi2R4__x!sr%Ri2S4__x!sz%Si2T4__x9!s4$Ti2U4__p!#L0$US4M!#8x@!#jT%2f!vK$NQ1oQ1tf:O2S4OQ1t!s%'r!#kS&4PQ4P!s[%!#GR$f7Q3Rf8Q!#G9$S4Q!#fU-!sG+Q1y!se%RO2S4S!#eJ,3!#B-1!s+A!#BL'!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$US4Tf0Q1rf\Q1sO2f\!#Ny'!#\:'!#ZP'!#jO%ZPf[Q1wf]!#Iu%OfRfT!#OO/p,9Hlen!s2&6H!s/&3HS0p,4HZP0O!#CE$9i2V8__sat10!#Lz$V!#Bg,!#DG~!#DGWi2W!#My%!#F>$W!s+$VO:g01UCS4UQ10Q1BO1S4VQ4V!yK$dQ1AQ4VO1S4Wg01U]S4XQ1QfBQ1l!#Ml'!xx$wf@!vp%!#M\2O1Q1ZQ1[O1O4g01V]Q4Vf0O2S4Y!#t7%2g01W?S4Zf0O1g01X<S4[Q!#p;1f>O3S4\O1S4]O3O2i2X2bs!{v$XO2g01YVQ4\O1!#md+4]!#Bp$4]!#sc&8!#t=$4^O1S4_O1S4`!#m4%ZeQ1vf@Q2K!#OYM3bQ3cQ3dQ!#E'v!#Da-!#OY'!#OS1!#?W&!#?L+!#7eD4F!#5=%!#5/:Q29f!{4%!#LU~!#LU~!wn~!wnI!#7C%!wt4:!#D=C!#C18!#B793O6S4a!#T9BQ3V!#;<&s!#=J,bO7S4c!#=OG!sk$E!sk&2K!sk+!#;cGU!#:H&of1Q1rf0!tU%2S4dQ1pf1!sw$!#8X3Uf!#`/&[O2f[fSO!#^%$!zQ~!zQeO5!u&$uQ1vf@O2Q2MO2f>Q!$/~<Q1H!#:F+1MQ1Of?O:!#6w&@Q1ef@!$&~&vQ1jO3S4eO2Q1l!sx$!$'P$!sS7UQ!#Hu$f!s[&g!s[$g01[LS4h!s^@;O1!s[&i!t8'ZP!sX@5!sX+j!sX&1S!sW?!#Jk$!#H}$kO1!sd+l!sd$Q1|!v?$g01\XQ1H!#99$S4m!sw>8Q!so0n!so-P0g01]n!so-o!uA><!sj+p!sj&MO1S4q!sY>>O1S4r!s\&s!s\&OO1S4t!u$>W!t7+u!wa'_Cg01_ag01`hQ!#TA%!#v>+3!s9'!u;%v!t&>D!t&+w!t]%!s`'1S4x!$1r-!s['2p!sV&y!u5&vO1S4zO3O2!s$3Q4UQ1F!s%$og01aTS4{!$,w$RNGg01b\S4|p,2fxfB!t+$?!#<j,8!#Nu&!s++C!sA-!s%+hO1S4}O1S4~O1!s$,S50!s5/!s9%!u`&52fGg01c]S53O5Q!tQ'0!tQ7!tW+CQ!sx74!sx&5fGQ53O5O4!w/$P!w500!w5-gO1S56!s\&7O2S58!#AS&!#AP$yfC!v[$!{y3!sk/VO1S59!sk&:O2S5;Q1lQ!#A=5CO3!ty$3Q16Q1EO1S5<Q!#pH%1e0S5=f0Q3iQ5<!zc-:!y%&!s?&5:!s/'7!sQ4k!sQ+7Q5<!#Zb$O3O3S5>O2g01f7S5?O3S5@!u@,!#tY$5AQ1efD!s2%B!#Iy&i2Y1rpB112Y!y['i2Z1RpB012ZO2f?!sn,BQ!#55?CQ!#4w%Q!#4r5CQ!#4_?CQ!#4L>CQ4lO2Q!#3k3CQ4nO2Q!#3:3CQ4pO2Q!~w4CQ!~a$!~Y4CQ!~F$!}m4CQ!}Z$!}M1CQ!}?$!}7:!se/D!v/?D!v/AD!v/@D!v/:D!v/:D!v/:D!v/:D!v/:D!v/7D!v/=!#4>-Q!#49,!~a+FQ52fKQ!~u255!s:&!~<5!}t5GO!}t4!}T<G!}T+5<Q!|1+!|$%Hf!#Rx0!{x-!{s+0!ul,F!xK?G!xKAG!xK@G!xK:G!xK:G!xK:G!xK:G!xK:G!xK7G!xK>!sc/H!uhAH!uh@H!uh:H!uh:H!uh:H!uh:H!uh:H!uh7H!uh;!{3DJQ52fO!{36O!{3LKO!{3MK!{3>L!{3QJ!x+AK!x+@K!x+:K!x+:K!x+:K!x+:K!x+:K!x+7K!x+<!sa/L!uG@L!uG:L!uG:L!uG:L!uG:L!uG:L!uG7L!uG9!zKDNQ52fS!zK6S!zKLO!zKNO!zK>P!zKQN!wc@O!wc:O!wc:O!wc:O!wc:O!wc:O!wc7O!wc:!s_/P!u#:P!u#:P!u#:P!u#:P!u#:P!u#7P!u#7!ybDRQ52fW!yb6W!ybLS!ybNS!yb>T!ybQR!wC:S!wC:S!wC:S!wC:S!wC:S!wC7S!wC8!s]/T!te:T!te:T!te:T!te:T!te7T!te5!y$DVQ52f[!y$6[!y$LW!y$NW!y$>X!y$QV!w%:W!w%:W!w%:W!w%:W!w%7W!w%6!s[/X!tK:X!tK:X!tK:X!tK7X!tK3!xLDZQ52f_!xL6_!xLL[!xLN[!xL>\!xLQZ!vg:[!vg:[!vg:[!vg7[!vg4!sY/\!t1:\!t1:\!t17\!t11!wpD^Q52fc!wp6c!wpL_!wpN_!wp>`!wpQ^!vM:_!vM:_!vM7_!vM2!sW/`!so:`!so7`!so/!w<DbQ52fg!w<6g!w<Lc!w<Nc!w<>d!w<Qb!v3:c!v37c!v30!sU/d!sU7d!sU,!v`DfQ52fk!v`6k!v`Lg!v`Ng!v`>h!v`Qf!uq7g!uq,g01fW!$lC2!$nO8Q!$u:%1gk!$u:'5CQ1S!s?+iD!u7%O2S5D!$vR$fnfmflp,1AffOB!#ff$j^S5EQ1Qfm!$Y>$!#e#12G!#dn+FO1S5G!v~%!sZ+!$g:%!#g,18Q5FO!#eS,O1S5H!w`&rQ1qQ5CO2S5Ig01kkS5JQ1Qfn!uY$Q5CO4!vo%!sT,1SO2S5KQ!sO,P0Q1S!sO55DO2S5L!sO-WBQ5D!sO/!u0&!v0$!u/-4_!tv'MO1S5NO4!sP,LQ1UQ4^O1S5OO4!xP'!#3<&!sM%n!v]%!v>1n!v>$!up'5I!tf&o!u`7!uU+o!uU7!uJ+o!uJ=nQ1KQ!u0-nQ1LQ!u$1!|kDkQ52fp!|k6p!|kLl!|kNl!|k>m!|kH!ua%p!wD7q!wD9r!wD@r!wD@r!wD=q!wD2q!wD6!sS+r!ti9s!ti@s!ti@s!ti=r!ti2r!ti3!y,DoQ52ft!y,6t!y,Lp!y,Np!y,>q!y,Nt!w,9v!w,@v!w,@v!w,=u!w,2u!w,4!tS/w!tS@w!tS@w!tS=v!tS2v!tS1!xXDsQ52fx!xX6x!xXLt!xXNt!xX>u!xXI!vo'y!vo@z!vo@z!vo=y!vo2y!vo2!t3/{!t3@{!t3=z!t32z!t3/!wzDwQ52f|!wz6|!wzLx!wzNx!wz>y!wzI!vO'}!vO@~!vO=}!vO2}!vO0!sk-p+01@!sn=~!sn2~!sn,!w=D{Q52p+01A!w@5!s=,!wCG|!wCN|!wC>}!wCI!v8-B!v8<!sD$!v;1!s9&!v>+!sQ/C!sQ5C!sQ'!vgC!wi$!vj&E!vj9E!vjK!w?$!vmM!sU%!vp<!uh$!#9fL!tx%!v#4F!v#'g01m7S5Pg01mXS5Qg01n`S5R!sN&Gg01ofS5S!tE$g020jS5!$\J$iQ12!uZ$iQ1!vF&!s1+D!sE'c!s/&!u]9CO3O1!s\&,2spQ37Q1!vE$S5U!$+9&O3g021GS5V!s0$2NS5Wg023QS5XO4S5YO3S5Zg024US5[g025]S5\Q!%@B9!s%dbO1S5]O1S5^O1S5_O1S5`O1S5aO1S5!sD$cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5z!%<4%5\Q!sA%{O4S5|Q3iQ5QQ!v5$6eS5}g027mS5~Q5~!sR$tO1S60g0295g02:=!s;$uO1S61Q5{O!$Wy$O2S62g02;ES6!%;8+1O2S6!%:O$!$]l'65O2S66!$4q6!s%AC!s%?2J!#Nv0!s$ES67!s,%8!wz$[O1Q63Q1qO1O4S69!v5%g02<MQ5?g02=U!sF'!sN/:!v]+Q5}Q62Q!uU%;Q!s}9<!sU,6!$P`'!sO+5\Q!wv$6=O4S6>!sR&6:Q37Q5Q!{Z$6?O3S6@O3S6AO3S6BO3S6Cg02>G!}E'Q!%@c&Q1cfv!%@3$!s4$!$Y;%Q1cf0O!$Zy$1!$x^N7Q1vp+01KO2S6D!$oR'p+01LO!$mA/p+01MO2O!$oX06E!$oX-p+01N!$o[36F!$o[4!sP$!st0!sP$G!$o^yp+01Z!uF5[!tP,S6H!$z\8!$M6>!$KUA42Q3G!$R#A!vB$8!x7+f0!x6%!%'j%1cO!%%c$!$RD~!$RDeE!zK$uQ1vQ3RQ2Bg00k1S6I!#66$6JO2S6!yy$LO2g02?UQ1cQ6Lg02@8S6MQ1!%GC'cO2S6N!wo$cQ6LO2S6O!#=w$!s<+!t6-!%6P$6PO2S6QO2S6R!t-$@cQ6NQ6O!s+$Rg02AL!s1$NQ2yp-0Q6NO2O3g02B2S6SQ!$bl%r!wF$i2[1!%J'$[!s9%Q12g02BW!$}7$0O2O1i2\1y!sJ$\!sP'cQ1cQ2y!}B%O2Q6LQ6Qg02C5S6TQ1!$d&4u!t<$!se'!s19u!sS&!s~$g02C[S6U!ta+D>S6VQ1u!td&4O2i2]1m!sc$]!s+$2!${U$!tf'vO2Q6KQ6PQ!ta83R!taE!sJ$!ta+Q!t\'Q6VQ3R!tW,!tR0!wm$!sW&!wv%WQ6J!y<$2DbQ13!tQ,6IQ6I!tT;3!tC'If0O1!t3&[Q1bQ2BQ6WO<OBOBO<O6!#5WM6DQ6EQ6FQ!#4%V7Q1vQ6PO2!%??+!s4$!#3l$6Q!#3b+X!#FQ%!%$5-6P!#6$2!#5}/!se,!#5s$!#5@+6XQ2~Q2sQ30Q2lQ31Q2fQ32Q2_Q34!#5F+]!#5F4^!#5F-YQ35Q2UQ3gQ2NQ3h!#5FE!%04W!$Zy,!#>]35M!#=S-ZO1S6[!$ZX'!$reC!%1v,!%0e<!tkE!$r%$4FQ1?O3S6\!$\l&6]!%1HF!uO$rf0Q6[O2Q3PQ1oQ!%1'%Q2k!#;w2!#8$,p,7!%84$1!s0+0O!$\/-!$kn~!$knc!s+$!$kc&4O3O6O8Q4UQ!$k\-4WQ4X!#@Q%H!#M4$g02EGS6^Q!#Jy$CQ!#Jt:F!#K#3!#JtBDO3O1Q!#J_-Q5VO3Q5WQ5XO4S6_Q5zO2Q1YO2O1Q1bO4Q!$lL+Q!$lG$Q6^Q6_Q5{O2O3!#3i%XO2eQ!#M1+Q5YQ5|O4eQ5PQ5QQ5ZQ69Q6Bg02FKS6`!#C:+!%f{&!#Lk0!#DQ+!$nX/!u`%!$n[,S6a!#HC'2fAf1f0p,6Hrng_S!s/'L!s/'Dg02Ga!#R'%1Q!tJ%g00Q2g00RHg00S^!%adX1COCS6b!#6R~!#6R-!#CUB!#C,73ZQ!%:`%p+01^p+0!wJ%TO!%:i~!%:iiS6c!v{~!v{f!$r,B!%10[4I!#88'!sS?4IQ3VQ4K!$l?&!$rs<!#Du+!$~F+r!|~,yO2O2!$s=~!$s=~!$s=,3]Q3_Q3`Q!%?]6p!#Nf$S6d!#O4/N!#>L4O!#O44e!#O42!#@23S6f!#O48PO2S6g!#O72h!#O7}\!uI5]!#@o-i!%?u-!#@u/4MQ!%&r%p+01b!%\z$6j!s3%!%&{Ep+01a!#7Z%c!#Kz%kQ1Op+01Xp+01Z!%'2SS6l!xj$!#>9~!#>9vC!#>3E!#<C%66O2Q68!#<l$!%&K&!#<q;!#YX&2O3S6m!#<y<69!#<y0:Q6A!#L_&qO!#Xn&6^!sR$!sz'S6nQ6nO3!ss4:O4eS6o!sv-<Q6@Q!#=lFqQ6a!#==CQ6bQ!#8>~!#8>~!#8>c3D!#8>G!%+1%!#8>Oq!~j,!#84~!#84~!#84J6dQ6eQ6fQ!#6[v!#63<!%<zA!%Lo,!%J/D!%IED!%GlD!%FrD!%F5D!%EXD!%D{D!%DFIQ4H!%C5,LQ3D!%Bi]!s+$N!s+$O!s+$P!s+$Q!s+$!$tc$S!s+$T!s+$U!x&B4NQ!%Ah-!%A^-4QQ1|Q4S!|p$!#t%,!s+G!%A#[Q!#;R~!#;R~!#;RM;!#;R;!#;3?<!#;30>Q6?ft!tEN2O!%@C9!#<v<=!#Ri@6>!#<n2!#o@%Q6og02I<S6p!sB%O2O6!s$,g02I]S6q!sr/!#pW%|Q6CO3O4S6reQ6rg02Jd!s?$!tG'HQ6_!$~f%!#pZ$!s/%!#pl'<!sA49!t&,!#q/'!s$,S6sf0O4Q!t\+H!up$sO4S6teQ6tg00LUS6u!#}$%!#|}$!$y,$S6v!$N}3!sD%!%$=%iQ1jO3O2S6wQ1l!ub$!#rU$x!sY<n!sY+y!sY&F!sY%z!sY54eO2S6{!%#v-S6|!sN6gO2S6}Q1lQ68!sL%~Q2=O2S70O2S71O2S72O2fTQ6uQ6xQ72p+01@!s4$zQ71f~!s1$|Q70fp!s1$~Q2=flQ1j!%[R&!$%L%!tF$6v!t9$!#[0&D!#[0;G!#[;3!#[0BE!#[0A73Q60!$&V2!wD$Q6^Q73Q61!sD4y!sD,5\Q5vO1S74!sL4{!sL-z!sD4}!t0-3!w+$S75!sL&2=!$'1&O2S76eQ76eg02L2Q73p!$%q'1!#lH$M:S77O2S78!&B]%77Q4rQ60O4Q3iQ!s=/1iQ61!s=6nQ74!s=6vQ5z!s=54fQ75O4Q37Q78!|%/S79O3S7:eQ7:Q6u!#BO,OO2S7;Q1rQ1OQ2MO2S7<!#q^$!sJ'!|V$O2S7=!#M~%HQ2kO2S7>O2S7?!sQ3GO2S7@!sQ&G!#NQ$7AO2S7B!sQ&!#ru+[O2S7CO2S7D!sm/!yE:FO3O1S7EO2S7FQ1rQ7EQ4`O2S7!tB$H!tX0!|R$2S7IQ1r!$,s$!uS%JO2S7K!|?&LO2S7!s=$NO2S7OO2Q6uQ7;Q7<p,4HDC0!#Cb0!#IR-!#Cn$!#Td6!sr$P!#Td/O!#md+g!#TZ17Q!#TZ2Q!#TZ37R!#TZ8Q!#|h37S!#DzuY!#Dz$fE!%lk$7T!%JZ2!s%;!%kD%!%k>%g02NBS7U!s1&kS7V!sN$yO2S7W!%l:%5]O2S7XO3S7Y!%ku%!sX$Q7WQ3sO3S7Z!%l4&!%lj$!xo$[Q3lO3S7\O3!%lF%!%lD+S7]!%lBD!s+%w!%j5-f9Q3~!%k&$!s9/!sV/9Q12f4O2S7^!s`3!sG%{!%k=/7_O4!%l\4!%l%8|!sw3!%kt+S7`f!sd6z!#7`%!#rD_!%fa-XO2S7a!#q{J!s}?7a!%eb,!}0$b!s}K!%l}e8!%J~$7cO1!#tB+48!uJb!%f%14KQ7b!z<%!#t8-7!$4l$3S7d!vgg!uQ0m!%S#+7e!s}mh!s}-f!s}l7c!s}-g!s}d!yd+!%mG,7h!s}f41!su+i!#OwH!#ys$!xN+S7j!#Oo0!#Os~!#Os=1pQ1qf8O2S7kQ1rf9f7O2S7lQ1oQ1tf;O2S7mQ1rQ1|f3Q4R!%UY%!#PM3rf9!&JP0!s+S!#PM[f0Q!#fJ$ap!#f\$x!#fRF!#f=%Tp+01Wp!#fB$4HDC1!#fIR!#Q&$!#\h-J!#PX,!%Zb~!%ZbL4Q6uQ7?Q7O!s/$=Q7>!#brM7PQ7QQ7RQ!#>t~!%bI~3IQ4a!#6Q-I!%`tHS7n!%`w'Q20f1O2Q!&AN0!z@%S7o!#mt'c!#BU+bO2S7pO2!s=$p+01YO!%a#~!%a#i!y/~!y/g!#4}>!#Dv0Q3s!#D10aO2S7qQ3l!#D+5!#D%89Q12f3O2f8!s>07^f8!#BT,8!#DL25!sC1!#Bq+!#C\-!#Bp%!#C$2!ss2|f6!ss=!#CLa46!%ix+!$NIS!s%~Q18Q6ZO1!s$~1S7rO1S7s!$94L!%o+O:O6!#>LF!&32'!#F`~!#F`%8Q!&4O$!#?f'tQ48O7S7u!tIC!#DdD!#D/D!#CRD!#BuD!#BH,6]!#Aq~2Ui2^4__p!#d4$^!#3}A1pf7Q7sO2Q1of9!$In$8O!$fL%7kf;O2Q7k!s%&1r!#BN'vQ7vQ1rf8!&]%0!#Ai~U!s+$^f0Q6j!#Vu+cO2Q7pp!$%ENcp!$63&Yp!$%7V!#:k$!%uP~!%uPd!#Al$BQ7N!s/$@Q7A!#;c~!#;cbQ7nQ7o!#G4'b!w^$!#?X~!#?X~!#?X~!#?XQQ!#EaW!&#m,4b!&#;O4dQ1rf1Q1sO!&#&=!#E7'w!x[~!x[v!|d&DQ7MQ6uQ6NQ7C!$L?+!$LS+!sN&HQ7L!s/$FQ7G!}4~!}4m1r!#hf9a!#hf$xQ4`O2Q7xp+01R!}V~!}V~!}V~!}V~!}V0!#CV:!&3AM4`!#B+,y!#CI,7y!&2dY!&<i$!~]%4`!~]?Q7x!y[~!y[v!~-&KQ2=!s/$IQ7J!~-~!~-e1!$]rt!#N$R!&,%-CQ4>!#LEDO1O1S7zO2Q3E!$mc+S7{!#XJM!#FQ$Q7zf0O2S7|!#XA1f0!$Ui%4Hsp!sH$}!sd$!#4q~!#4qq!#wF?!z$~!z$-!#us,!z$v!#n3'!z182H!yC/~O2O3S80!#hl081!#4|+j!$cZHQ1|f0Q7~O2S8!#gK$S83!#4z$!'2i1!yZ11O2S8!$Yo4!#dt~!#dtZ!$-y-!$-{%!$#/%g02OTS85!$-}%E!$-};H!$/03!$-}+7E!$-d=86Q5tO2S87!#~c$87!vu$!$&c0Q85Q86Q5uO2S88!sO&!#Pn$!sO9vO2S89!sO&9Q!'E',!sO2wO2S8:!sO&:Q6[!sO;xO2S8;!sO&;!#:q'!sO5yO2S8<!sO&<!uC'!$/_-O2S8=eQ8=eg02PXQ86!$/\&3Q1!sD$>Q1T!$rp%5tQ2MO4Q3iQ!s=0uQ2k!s=6vQ1sO4S8?!s@4wQ6[O4S8@!s@4xQ4`O4S8A!s@4y!tJ&7Q8>O1S8BO!$8}-8CO2S8DeQ8DQ1jQ2=eQ2!uJ$Qa!yF&F!yF<I!yQ4!$5EBG!$5E@Q8BO2S8EeQ8EQ6ug02RjS8F!$:h%L!t_&G!t_<J!tj4!t_CH!$6~A8GQ1Tg02T2S8HQ3Lg02U8S8IQ!%3v%UQ4~O1S8JO3S8KQ5?O4S8LO4S8MQ1oQ!u2-!sp$Q!sk$Q8IQ66Q68!%3A%!%1a%8NO3S8O!sk&PO4S8Q!skB;Q68Q!s^%R!s^&SO4S8T!s^B!%1S,vO3S8U!sc&VO4S8W!$2y$8XO2S8Y!$2o$!$1+%}O!#w<$|!$3V$8JO!$rx$!%0vVPO2S8Z!$3&/QO!$^E3RO!$`h28[!$342S!$3438\!$348SO2S8]!$3718^!$`h}_!uI5`!uI,S8_!#Cej!#A~-!#eOD!#<t2Y!#<X$`!#fr&!#<DE7|!v|'|f1!sh%!#<7/Q!#B[~!#B[x!zw@8ZQ8[Q8\Q!yFw!xvm!#AT,!#BfN8JO2O3Q3EQ!$~t'!xsG83!~n%f1!~k,!xs08!$te~!$tei!#Ae%!{3&Q6^Q8GQ5zO2S8a!{?&!u\%Q8a!u],O2eg02V>S8bQ8GQ8KO2eQ3Lp-0g02WCS8c!#6o&LO3g02W`S8d!#78,g02XdS8e!sL-S8fO4Q!sv&fO2n!'W\&20101eQ8MeQ6uQ8QQ8Y!#7<,|g02YAS8g!$|v5J!$|v/8h!$S9+S8i!%96%65O2S8jO2S8k!$Tx$!uf+kQ8N!#8277!s_,l!%2R,5!#5E'!sv%m!#5>&n!s/'o!%2X05!#7b4p!#7b/!sn%q!#7X0r!$sQVTO2S8s!#9g/U!#7D4VO2S8t!#9j2u!#9j2W!u-5v!#9j8W!#5o14S8w!#3GRg02Y^S8x!xO6_!xO1y!xO/z!v\$!vg'zO2Q8q!s4'!yC7a!sr1{!$ys,8j!#<w2!#5'$f3!$G8$8|Q2sf6!s3&}Q2lf9!s3&~Q2ff<!s3%90Q2_f?!s3&1!wP,d!wP5e!#;n,92fB!s[&3!#QZ%3^Q36Q2NfL!s?&4Q8nfO!s3&5!$HiD1!$&t4!$HN$^O2S96!$HI&!$HR'ZQ7[!#DR%!$'#F!s+5wf:!$%g,!s2/3!s>1!$'V0:!$'y/:O2S97!sd/S98!s]43|!$'p/:!$'p:!s+/!$'l%!so+}!t319!u&2!s^<y!s^1:!tB%S9;!#V6C!#]OV!#@],!s+%7b!'+i&!'Ea'CQ1VO1!{z$9<Q!',c%9=Q4IO3S9>O!$Emk!$Ft-1!%Uj&O3S9?!t24IO8S9@O8!tDf!$I^+W!uZ%A!#Xy&9B!t,`9AQ42Q9<!su+C!suD!#i187t!$,d:<O6O7S9D!u}f!$MhK!$+c~!$+cY!#I%T68O2!$q-9O8O8S9E!$HBri2_5__x1!#;7$_!s+$!$HQC!'qg'|Q1|f6Q3Rf9Q3SO2S9FO2S9G!$l2,2Q8qQ3[!#8A&H!#9^%1t!$l;$f:f;!$c'%pQ1q!#5`$If=O2Q9I!s%,!$-D$!sC$JQ9J!#Kk+:!#@j%!#:c-!s+MS9K!#=[,!$IFX_!s+$U!$B/'k!$aR$9L!#<n%l!%0O$9Mp+01j!sH&O!$IiG!#=f19M!#=\&9N!#=\1f<p+01]p!$Jt&c!$`v%!$/MR!#HM$9i2`!'5j&!#rI$`i2a!s8'!%ZP$a!#H5$!#HG,I!#Hk,!#H}$!#I7$!sz%!#I[$!$uM~!$uM9!s+$ai2b!u6'!']q$b!s+$`g02ZOS9OQ8i!vg$g02[!&8V$2Q8jQ1qO3S9PO1S9Q!s<&!#B@4K!#B@/9R!#C4,9SQ1|Q3RQ8jQ8gQ9S!#BR%Q2E!s3,!$zV&g02[IS9T!s@'Q8m!#L2+2E!tH6L!tH1U!tH/V!#H4$9W!#Bc$9W!#Cu/g02\0S9XQ!sN&Q1r!uf&2S9Y!tE$!s7$!tE8M!tE1Z!tE/[!tE&\!#Ez$9\!$}1$!tE-WS9]Q!sN&Q9!$}`&!#F:7N!t71^!t7/_!u-&q!v]-]=S9`Q!sA'!t&+!u;8O!t&1!%KS,S9b!sg&b!t&'!x'$!s<&!sw;P!sw1c!}Y2Q12f5Q2yQ2zQ!'o<$!xy&8meO1S9dQ1o!']~%0!sA&S9e!#N_/8lQ8oQ8pQ8r!#s[5!#MBC\O2S9fQ29Q6Y!#5V&g!#Lr2_!#Lr39h!#Lr8_O!#Lr29i!#Y;X!$@>B!s%-!#IS8_O2!s7'o!s+$rQ96O3!#Id2!sC&p!s+$qQ1:!x\%j!$kH$9k!sV'[!$kb&VQ!%`b%!$NC%!#gv'!$kQ19l!#JML<!#H=,<!#JM0!#HI/<!#J@/<O2!sT/O4!sd%!t%-7^!sY2;!sY3!sW23}!#Jm/<!#JmF!s+%|!u;3!s=$97!t=5!#Jw;!tY+y!tG3O4S9m!$Y/Z!#G~J4}O2S9n!#E2&!#FF9>!#FF$o!#FFC!s=8g02]c!tuU9?Q42!%?2+O6S9p!#E%H9>!%7%,D!sr&3GO3Q9nO3S9q!#a:,!#J_`!$hv+CQ1<!|T%r!#Jo's!t,C!#K9u?O6!$o_g!#Pw'4KQ9rO3S9t!$ob$!$oOK!#KO~!#KOv!#gZ2N!#gZ5!#KO4uO!$lmx_i2c5__x1!'Xt$ci2d!s5$!$R8$d!#Kf%B!$RDF!s%/!#J}&;O2S9vf<O2S9wQ9Pg02^G!#;R&x!#Ch-f8Q3Rf<!#=e'!#_j,!#CY'f2O2f=O2S9z!#>g'1rf;f9O!%{6&<f=!#LM$3QfA!#^M%|f;Q!&9E$<!#D:$MO2Q9v!s%&!#LY$!tw${Q9{!#f3$f;!#f2+!#LGF!s+5S9|!s;2!#L_`c!s+$d!#Lk$!s+$^!#Lq'h!#Lq%}Q1rfHQ8jO2fH!#A\%i!#L}%~p+01g!sT&x!#M$IfIfGfN!#LY'^p+01`!$onYIS:!%M[-!#K`~!#K`?!s+$bi2e2H!t^%ei2f2r!s2%fi2g1q!s1$gi2h2H!#NM$hi2i2H!#L7$ii2j2H!#NS$j!sg%!s+$L!#oh766O2S:1!#m$0:1!yt,O2e!#nk&O!#oc'Q!#o^+PO3Q!#oY/Q!#oT+PO3S:2!#oT':2!#oT5Q!#oT$TQ8X!#oT-Q8gQ8h!#JZ$:3!tm23!#no9!#G6/!#mRK8sQ8uQ8vQ!#kyTQ8xQ8y!#IE%!#k9$y!#kG18{!#M~/!~t&!#xz$8|Q2sQ8}Q2lQ8~Q2fQ90Q2_Q91Q92Q!#i{3Q94Q8nQ!#imPj!#FC%96Q7[O3!'x+0!s@+X!#FD'!#ij7!#fU~9=!#<72!#d`/!#]yt!#9N$!#90%!#]pI9GO2Q!#]C'!#[lo9LQ!#[RY9N!#6I$!#[2p!s+$`!#4:,!#Zr~!#Zro!s+$!#Zf%Q9O!#3F&Q!#ZI'9RQ!#Yt/R!#Sy&2E!s3,!#=P'9T!s;'!#Yo29U!#4G%4!#=X$:4!~B0Q9X!sI'Q!#Y219Z!s`&5!#38$:5!#X]/Q9]!sI'!#XX/9^!#3j%!#X''Q9`!s<+!#W~-9a!s:&a!#WQ/!s<&!sJ&c!s4+9dQ!#VRg9fQ9gQ9hQ!#UI~!#UI%!#Sc,!#P#D!#NkZQ!#M{K=Q42Q!#Mb6!#G:|!s+$c!s+$!#G$Z9wQ!#F^'9yQ!#F/,!#DF~!#DF$Q!#BG~!#BGR!s+$!#AX$!+JX$g!s+$!+IC$i!s+$!#A|E;O2S:6!#@516!#A|7R!#A|6S!#A|=SO3S:7!#A|+7!#A|5T!#A|$W!$]4%!#?d%i!tZ+8h!&@]$!$BfE!#amCRO2S:8!$01/SO!$'_3TO2S:9!$011::!#b=2U!#b=3:;!#b=8UO2S:<!#b@1:=!$Bu}a!uL+7p!$,{':>!%mHY!%Mu@x!$+M/2Q7`!+:ND~!+:D1!%M1&7_!%LV,S:?!#5zC!$##f!+9s+:!%m|C!%'9D!+K2D!%oTD!%Icm45!$jH+:!%p1O!#ZLD!#~SEJ!#Yo;!%GW~!%GW97k!#Wq%9f2O3S:BQ7m!|B%f3!#}</!#}//Q1|f9Q3Rf:!#Y8&:C!#~T-!#9j1!s+M!#:<Z!#}7+g!#WD$:Dp+01f!s8%!%GgGwp!#WT$cO2S:E!%Gw%Y!#H['_!#HVY!%Gw-!%rk~!%rko!#9KY:8Q::Q:;Q!#7ov!#7Q[1!#s^3!#s9'9kQ!%^|7!#rND!#7^%:Q3wO4S:F!#8?1!sL4!#pR$9!$;n/:G!#qAD!$>}098!#8s1!$>A1{!sV3!$<x%!#9&C!#lCC!#8UD!$7wa!#hw'!#kYS!#92f!#8U~!#8U2!#qy%HQ4F!#kQC!#Xz~!#XzB7l!$7''2O3S:HQ1oQ9If<O2S:!$6s$|f3!#ib%:O2S:J!#ie'!#9,4|Q:C!#F4+!#8o~!#8o7!#Z@+!#8h/!%YTI!#8^'\!#8^2!#hgS!#7b$!&+K~!&+Kv!#M=72O2S:K!$=d/!xX&K!xX,!#MB,U!#MB6V!#MB=VO3S:L!#MB+L!#MB5We!$u^,g02^!sr0!$qW$!su$O2S:MQ8LQ3iQ:MQ8P!s/'S!s/'VQ37Q:M!%y9+S:NO4S:OeQ:OQ5PQ11Q11Q77Q1!uq$PQ13O2S:QQ:QQ11Q!s7$p-0f0!sM+p-0f1g02_mS:R!&WG&TQ1@Q13!&-Z+!$oK$M!$oK;P!s1,O!$oKHNO3O1S:S!$oN<f1O2!&l>$f!&j\%k1si2l1kn200112\00012112k12li2m1a!s?&m!s?'\12!#w_$mS:TQ1T!uw%Q1T!ur%!$p?$O4Q1bO4S:U!w,$Q!sN666Q68O4!&1E+S:V!sS=;!sS4W!sS=!&2N+!sX0X!xX$QO1S:YO3S:ZO3S:[O3S:\g02a2S:]!ws%!$o[$7~!&yy$p,3RgfQ6Mg02bHS:^!&{/'1b!{c&!$pr%2BO2S:_Q6S!$w:%:^Q6IQ1pg02bbS:`!s`,!sX'!&I'$!$9\':a!&lJ,!$p{VQO2S:b!#U//!,4>+!$ox/000S:c!#Tz2T!#Tz4!+kF0!#Uf/!sF$e!#Tm}`!#W;4a!#K1+S:!+Mbs4I!%\>+!x=%g!#?w'!#='8Q:_!&HH~!&HHjO4!yeN:bQ:cQ:dQ!xKw!w{81!'#\_3EQ!$u%'!%8gFf0!%2G$1YO2S:h!yf$!%21+!'#f~!'#fl!x;~!x;~!x;C!#GM$8`Q:g!#GM$80!xFNQ1|Q:h!$B|$82!xE~!xE{O9Q!#>pCH!#>p;KQ!%/H2!#>pBI!%/=A:i!&sG3O2S:jeQ!s&'5PQ:QQ:TQ:VQ:[g02cDS:k!u9'!'C^%Q1xO2S:lQ68Q9S!#;L&p,4Rsd!'+q&68O2S:m!s4$3!#=M'2S:n!#icbSO2S:o!#;Z/!,=F+!#h]/000S:p!#;Z2V!#;Z4q!$ti0t!#;Z2r!|xu7w!#;P2c!#;P-s!#XvY!+~4;!#Y&$XQ3s!$,-7S:t!~;+!#hmf!#h@f!#Uj~!#Ujv!#:X$!#gA;!#g?~!#g?<!#g3%!&/A1pf8!#g$%8Q9FO2S:u!#F5-v!#U3W!#fv^9}p!$>k+!#T|F9~!#T|%Zp!$>e,!%l`QS:w!wJ$!#Tx~!#TxuS:x!#f[ZoQ:pQ:qQ!#5%v!#4c[!#4fGt!#4f9y!#ff=:F!#dn%!#fL35Q!#f7>!#fq27!&$u0!,3O2!s@,S:z!%S+_!$T#$!&<x+:{!#6gd!#fRD!&hW~!&hWwJ!vD$L!#6g~!#6g0!$?BLrf9f2O2S:|Q:HQ:I!#du3rQ:v!#6w$:JO2S:}!#6j~!#6j3_!#6p\1x!#6s+]!#6s\CS:~!wV$!#dm~!#dmv;!#IB>:i!&~[8O2S;0eQ!s&'!#H,+WQ:ZQ!#H$-!#Gu%R!#Gu2:mQ!#GZ[!#8=~!#8=\!#EA~!#EA~!#EA~!#EAXH!#EA~!#EAm:u!#E#~!#E#4Q!#C^~!#C^|!#C[~!#C[~!#C[A!$'8'Z!$wK/9jQ7qO3!&F;A!#B/D!#AZ~!#AZ~!#AZ~2Q4H!#AZ~!#AZ_!#AQ>uQ!#AG~!#AG<Q!#?{~!#?{~!#?{B;!#?{91eQ!s&'!#?{+XQ:YQ!#v5&!#?{%!#`o-3RdcQ6MQ!#v3-!#`h&!#v8-!#VI+;2!#v=4Q!#v85:a!s96!#v2O!#j6~!#j68!#tHe!'Of,!#t=9;2!#t=~!#t=m!#W:~!#W:~!#W:<!#VY,!#9|~!#9|~!#9|~!#9|G!$;,$JQ4I!#r^$!#:/~!#:/t!#t0$v!$~V,!#:<~!#:<~!#:<~!#:<<9!#:<B2O!'<{9O2S;3eQ!s&'6p!#:A$!'</+g02dYS;4!t,&:i!$2^%:UQ:\O3S;5O3S;6eQ;6Q2!~#$:QO1S;7Q;5O2Q1dQ;7g02e_S;8Q1Qg02ffS;9Q5hQ3MQ3iQ3LQ5?!s/-7Q3L!$8d$S;:Q3iQ1AQ77O1g02h8S;;Q5{O1!s>-Q;;!'St'1S;<!sA0<!sO3=O1Q37!s9'!$9t,;=g02i=S;>Q51Q79Q8Cg014[S;?Q!#y+7L!#y73!#y+BJ!#y+3O2Q:NO5O!vK$3S;@dQ;@g02jIp,2fxQ1QQ!vI%;:Q;=!td%Q:Np!#zH-!ta-M!tl4!taCK!ta4S;AQ5V!#zh$Q51!,Cx%51!-Q5&?Q51O2dO3S;Bp+01OQ53g02kTQ63Q54O1S;CQ3iQ77Q5\!#?O$!s4,!z4&!s9+z!sB-]!sP0^!s40_!s4+64!s=-a!sK0b!s4+75!sT'=!s/'2!sO,5`!st,!+6Q%!sB,b!s40c!s40d!s40e!s40f!s40g!s40h!s40i!tL,!t~+!uK'60!sO-m!s]0n!s40o!s40p!s40!uG1r!s40sO!{e$!{b$3!s$aS;DQ37g02l]S;E!#3Z$5y!t<%!&6[17sO!&6[61UQ18Q7r!}o%F!sJ+!&6W'!&6F'!&657!s|71[Q!so-!s=,!#Fq%!sB8\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=85!tX95!tX95!tX95!tX95!tX95!tX:c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=%!&>R0!s$c!t4$HQ8K!s/'O!s/'R!s/'UQ37Q8H!#3'+Q37!$OB%8HO2!#3K$8H!~K%11Q:QQ77O2S;GQ1T!s4%Q:XQ6=!uJ%!s=0W!+Eh+!sB4V!sB>UQ5{O4Q37Q;G!#4l,9S;HQ6s!#@,%2yQ11g02mcS;IQ10!'T-$2S;JQ1TQ!s9,Q!s[$O4S;K!#@3%Jg02nl!#<`+3M!#<c%!#>O,Q!#>J$;A!#=N%S;LQ!'U:&8Q;KO3dQ3Ng02omS;MQ16f0O1Q16f1O!,pV$dQ16f2O1!-^7$!$[8$g030KS;Nf3f2O2Q!s/$!'nJ$;O!#FV$!%#R%;N!,Uo$!s/%0O2!sh&6f3O1!,z:$!sV%S;PQ;O!sB&4O1!t$$!%`$'315!-_`'0!-_`6i2n2b!$Pz$ni2o2b!%Iv$o!s+$2S;QQ!uR4;!#H+$n!s+$o!s+$2S;Rf0Q1?Q52Q1lQ51O1S;S!$9l%51O!'p>&;N!sK%O!s1';SO2O3d!+&/%Lf6f5f4f3f2Q1~Q;7Q;5!s+$!#Eh&!$=4$K!$=4;NQ!#AV2!#AKBL!$=4A;Tf0O3i2p1l!v2$pf1Q;8!yQ7LO7f0O6ON!+Zl-g031YS;UQ;Tg032^Q;HO1S;V!y%%oQ!,\n&Q5=f0g033bg034jQ79g036!vF$VO2O2Q5?O3S;W!vf$!+Yr,M!+Yr4!tD%75S;!'`;&PQ;TQ;HO4!+\J:KQ!#Cf$P!+\J2!'Vw$!u2$89!u2&YO2O1g039;S;ZQ;T!s_$g03:B!sG&[O3!+\{%O!+[K/!+]|/;U!x;&L!x;<!xF5!x;CM!x;C\Q!wA0!vn5N!vn8Q!vi+QQ;\!vi@L!+`5%Q!vi:\Q!v_%Q;ZQ;\!sy&!vP9!+aLFM!t=&R!+aL8R!+aLNNO!+aL9:!,I_$!+a37O!,'gH!xb1N!xb<Q!s1,P!xbIO!xbC]!xbCP!xbBSQ;]!xb@N!wK&S!xb:]!xb/]!sy&!xb3!v?0O!v?<R!vJ4!v?CP!v?C^Q;Vf1!v?51e!#:<$!vE&Q!vEBTQ;^!vE@O!vE&T!vE11!vE'^!vE/^!sy&!vE1!{yGQ!t5&V!{y9V!{yOR!{y;!w19RO3O1S;_!|==S!|=H!xv+Q!xv<T!s1,S!xv3;_!&Zu=;Vf3!xZ86!xZ-T!xZBW!tn&R!tn<U!ty4!zfCS!zfC`!yt@R!xe&!,Rh14!yt'`!yt/`!sP%!yt3!v357!v3-U!v3BX!v3&S!v3<V!v>4!v3CT!v3Ca!v3@S!v3&X!v315!v3'a!v3/a!sP%!v30!}#GU!t3&Z!}#9Z!}#OV!}#QVO!+tH?Wf1O2S;b!}#D!xd29!#HI$b!x[>[!x[&V!x[<Y!s1,X!x[IW!x[Cc!x[@V!wN&!,UP18!x['c!x[/c!sP%!x[1!uW/\!uW&W!uW<Z!ub4!uWCX!uWCd!uW@W!uW&\!uW19!uW'd!uW/d!sP%!uW-!{2GY!t1&^!{29^!{2OZ!{2QZ!#93$e!{5=[!#93H!x0'!$cS&Y!x0<\!s1,[!x03;e!#9;>!wl>Z!va&!,WI1<Q!'}N-Z!tb<]!tm4!ylC[!ylCf!y-/f!tj%!y-0!u?9[!u?&`!sN$S;g!uB+=Q1l!#iv%h!sH,O4S;i!+g>'!s{/!sa3!u}+[!u}<^!v04!u}C\!u}CjQ;C!u}+j!u-%37Q;E!z0%!v&@\!v&&a!xC1>Q!uw%!s=%!,/I&ef0O1Q;iQ;QQ!#Uo'5Q;h!#Ug&4!#Ug25!#Ug+h!#Ug/!#7:&!#nW$4!#nW,4O2dO3Q;hO3Q1~Q1@Q;hQ1@!u7;^!u7&!,Yq$S;k!u:+@f0!s?,O4i2q1b!x2$qf1Q55f0O6!s{;]!s{&b!v41?!#34%!s=%O4g03;E!#4%C_!ss&d!#4%8d!#4%N`!#4%P`!#4%$lO1S;m!#4+:a!#4+Bf@Q6u!{^1!w+-!u=&!,^9/!-B{N@O:S;n!uF,1ef@Q57O2!uu6!,^t5!sU%:!sU%!u|9_!u|%o!#7#31efB!#D6,!,_29S;pO2f0Q6uQ;nQ;pg03;_!uWM!zc$f@Q5>Q3Np+01Nf8O?g03=4S;q!u9+!+71$56!/IX+56!{p%5<eS;rO2S;s!#3j/^!#3j;a!s1,`!#8M3o!#3Q<g03=RS;tQ;DQ;r!w2%Q1lQ8{O1S;uf<Q;r!%0G%@Q;uO2O6!vh&;sQ;uO3Q!uG+A!uG'9!uG-9!uG-vO2S;w!uG0_!uG<b!uR4!uG-l!#:n>!uB%v!uB&;mf=Q;v!u:,m!u:/wQ!|3$!+<e,fB!zH$S;x!zK6a!y3%y!zN4B!zN$S;zQ1lQ7xO1S;{O3S;|!}61B!z5&b!z55S;}O2!#5T%!tG/6k!%UT&;~O1!sD$dQ1@!#W8$!tm2b!|:'!#5J$g03>!+/-$!sy%lQ;~Q;y!%5\&@!tM%Q1l!%cgdkO2!$y#/lO!%3O3mO!%}h3!$y-0n!+zK?!sn+nO!&Fr1!%5f|2:!u=42;!tM,!$y9Z!+Q~~!+Q~~!+Q~~!+Q~5!$:h8!$Yq~!$Yq9!+Qs@4S!~#-!s+G!%_ec2@!'[/$!s0$!'eSH2?!%_b$2A!&S$$1Op+026p+028!-k{Y!$9y$!$:9,!$;q~!$;qd8Q;xf1O6Q6uQ;|Q;}!#E@&{!#6R1!#?78b!#WD&!#6Y$!#9C&{O2Q;zf0O6!#87$f<f1g03?3f1Q5>!#>?$f0O5O2i2r2Hr!sd$!s+%fO4O4i2s3A1!$KG$si2t3A1!%65$t!%N&$i2u3Hms!s9$u!s+$Li2v4__rc!s4$v!sq$ui2w4Hin!s4%w!,5;$n211100001012!s/$!#6V%Li2x3Hf!tT%x!sSEy2H!|B%y!sRC!s+$Z!sL'0!sL-12[000i2z1!%xb$zi2{5Hacc!uQ%{i2|4Hac!uK%|i2}4Hsok!s4$}i2~3Hf!%yl$~i303Hv!s3$30i315Hpin!sk$31i324Hsc!vl$32i333Hs!sx$33i343ShDpB0134i353Sh!t|$35!t|+0!uv:363ShW!sS$6!sSE73ShP!sS$7!u~7!sS183ShI!sS$8!sSE93ShS!sS$9!sSE:3ShZ!sS$:!sS?212mi3;3K31!sS$;i3<2K5!s2$<!ucE=3K2!s3$3=!taE>3K24!sS$>!sSE?3K2!tU%?!sSE@3K26!sS$@!sSEA3K!#8{$3A!sSEB3K19!sS$B!sSEC3K!&M:$3C!sSED2K!t#%D!sREE2K!s~%E!sR=i3F3HK'!{T$Fi3G4Hh63!s4$Gi3H4Hcbr!s4$Hi3I6RDbit!|C%Ii3J3Hd!|B%Ji3K3S8!s3%Ki3L4Hta!|z%Li3M5H!/hT&3Mi3N5Hd_eq!s5$Ni3O5Hhold!s5$Oi3P5H!t2%013Pi3Q3H23!s3$Qi3R3H!%Wz$3Ri3S3H8!yZ%Si3T2HM!s2$Ti3U2HK!s2$Ui3V4reg!ss%V!v4$0i3W4!t/+Wi3X4!tL+Xi3Y2ob!s2$Y!sT$]i3Z2S!s`$3Zo").
Qed.

(** DJD: +0x4b4 .. djd_pc op, the distance join: the op byte, the bit drop, the dispatch *)
Lemma blk_DJDa : forall SV m ob didx hold bits regs,
  KC regs -> MEMIa SV m ob -> 0 <= didx < DCN ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 10 = zw (code_bits (code_at s (is_distcode s) didx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> code_bits (code_at s (is_distcode s) didx) <= bits ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
                            (mkst R (djd_pc (code_op (code_at s (is_distcode s) didx))) m s6a_rom)
   /\ KC R
   /\ getr R 22 = zw (hold / 2 ^ code_bits (code_at s (is_distcode s) didx))
   /\ getr R 23 = zw (bits - code_bits (code_at s (is_distcode s) didx))
   /\ getr R 13 = zw (code_op (code_at s (is_distcode s) didx))
   /\ (forall r, reg_in r [10; 13; 15; 22; 23]%bv = false -> getr R r = getr regs r)
   /\ 0 <= hold / 2 ^ code_bits (code_at s (is_distcode s) didx) < 2 ^ (bits - code_bits (code_at s (is_distcode s) didx))
   /\ 0 <= bits - code_bits (code_at s (is_distcode s) didx) < 64.
Proof.
  ltac2:(KReplay.run1z (kr_t_Iff3 ()) [] "#3J~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1pB1000g004ZQ12!s%%g019UQ!tH$GmS1A!t?$!t7&BO1S1CQ1>O2S1Dg01:AS1Ep,2spp,2ZPp,1Sp,2I0p,2P0g01;Pp,1sp,1cp,1rO3S1Fg00ZGS1Gp,1sO1g01<YS1Hg00NJS1Ig00O^S1Jp,1Sg01=f!sM%O4S1KQ1HQ1IQ!sC+?AS1L!sF,Mf0O:S1Ng005hg007?S1Op,3mem!tp$g008S!uW$09ep,1cO1O2!u,/P0f7f6f5O:g00;?S1Pg00DgS1Qg00ECS1Rf5O2g00EaS1Sf5g01E5Q!tQ+1S1TO2!sG$DMS1UQ1>g01B4S1Vf3g01C5S1WQ1Cg00A_S1XQ1AQ!vp%YO1S1Zg01CXS1[g01D4S1\Q1CQ1ZO2dO3!s{$JTS1]g00GPS1^Q1Mg01PdS1_Q1XQ!xq%`f6O!y\$O3Q!tN$Q1Vf4Q!tD$!sL$6!t?&aO1S1bQ1[Q!t5&b!t5&Q1]g01X<S1cg01I1S1dp,1s!u[+f7O3O1!t/15!t/1!uC$eO1S1f!t/-f!t/$S1g!t2$f7!si16!si-A!si&hO1S1i!si-i!si&j!si0PQ1QQ1Rf8O2S1kQ1Sf8!sm$!{f$lO2O2S1m!sM,:O2S1nQ1Sf:g00WYS1o!u/'!{J&pf9!vc$2!sX$cQ!ux3<O3O1f:O2g01F@!yv-p,2ra!{U/!{y6p,2WBp,3RNGp,1Cf?g01G[Q!zf0!se%!zU0@f?f>f8O;O?g00@\Q1Of?Q1MQ1`g00B=S1qQ!s%'g00B\S1r!uD%sO1S1tO1S1uQ1T!uC3O2S1vO7!uZ4>O3!|7$3@>Q1OfA!t9$TQ1vf?Q!z:$Q1_Q1`f?O2O2f1f9g00]:S1wQ12!ss4?O3S1xO2!x]$2f0Q1xO3S1yeQ1yg00UUS1zQ1pg00V=S1{!th,|Q1SQ1RQ1pO2S1}!x0%Q!sH,!sE'oQ1p!s=-S1~O2!#50$S20!s/'1!se'pO2S22g00X6S23g00XRS24!si/f1O3pB0000i202HapB0120S25Q22Q23!so'!t4+pB1!sF$6g00Y6S27p,1S!yl$9O1S28O2S29!s\%p,1S!yp&RQ!s@%:!s4%g00YgS2;!sb$28O2!t+-!u7$<Q!vE$!|2'!s%/!zx$O1S2=O1S2>O1S2?O1S2@O2S2AQ!vY+2@!vS2!sH%B!vM,C!s/'D!ub&!v8%2@!v2,!v+'E!v+0!sk,!v+'F!t~-;O1S2GO2S2H!t\-G!t\3!sH$I!t\,J!s/'K!t\1G!t\5L!t\1I!t\3M!t\%fEO2!tP+fF!tO1fG!w<3!tE/fH!tD3!x}1!sh$H!sh0120!u{'G!z\+2N!uy,!s=,!{21!sT-O!v,,P!s/'Q!v,0!sT'!v35R!v31O!v33SQ!}0'[bS2T!tC,U!wl-T!tq8!sT/V!tq,W!s/'X!wx1T!tq;Y!tq1V!tq3Z!v_'lO2S2[!vY-l!vS3!sH$\!tZ,]!s/'^!vM1l!tT5_!tT1\!tT3`!{2,!|m%aO2S2b!vD-a!v>3!sH$c!t\,d!s/'e!v81a!t\5f!t\1c!t\3gQ27p,2ZP!#3H%h!sP%!s9$O2Q!#3X&Q2;!sL,!#3T2if2Q1wg00]Tg00^:Q!#5q%!|,$eS2jO1S2kQ2df5Q!s3%lQ2]f8!s3&mQ2Wf;!s3&nQ2Pf>!s3&o!|j&T!|j2U!tR,fA!sR&pQ2JfD!s3&qQ2CfH!s3&rQ20!#Ee&0U5S2sg00^[S2tO1Q10Q2tO1g010QS2u!sK%_GS2vQ12f2O2f!sB$oS2wQ12O1O4S2xg00_eS2y!s8$g00c1S2zg00`gS2{!s;'aRS2|g00b1S2}Q2}g00bQS2~g00cUS30!t9%jNS31!s1%eJS3!#G^$7O2S33g01T`S34!sD%d@S35!sD$`O2S36Q!sR&!#?S%2S37O3O3S38g01SUS39Q38O4g00emS3:O7g00foQ!tn&Q2~O2S3;g00gQf0!x/'hCS3<g00hcS3=O2S3>Q1UQ!s9$iCf0f2O2Q3=O3dg00io!tN$Rf1O3O4S3?i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!zh$4i254__x2!s4$5!#J_&U!s+$^f0!#>b%1O2O2S3@Q3@O3!{%$4!s+$5f0f[Q1MO2i267__arith!t5$6i277__sat82!s7$7i28!s7%79!s7$8i29!s7&7!s7$9i2:!s7&5!s7$:i2;!s7&3!s7$;i2<!s7&1!s7$<i2=!s7%6!s{%=i2>!s7&!s{%>i2?!s7&!s{%?i2@!s7&6!s7$@!sN'A!s=&8!s7$A!sv'B!t@&0!s7$B!tF'C!s=&!uT%C!tn'D!s=&4!s7$D!u>'E!s=&!tA%E!s+$9i2F!s=&!tA%F!s+$8i2G!vX&!tA%Gi2H!s7&!ul%H!s+$7i2I8heq_here!s8$IO:g01UCS3AQ10Q1@O1S3BQ3BQ1P!xB$?Q3BO1S3Cg01U]S3DQ1OfBQ1]!#D?/@!#KF$Q1qQ1rO1O4g01V]Q3Bf0O2S3E!#Ik%2g01W?S3Ff0O1g03AJS3G!#Dg3@O3O1O3O2i2J2bs!y}$JO2g03Bbf1O1!#IL'Q3Gf1!#:A&!s2%!#IK&6Q1<O1O1S3HO1S3I!#N_$1YVf2!sg/1cf2!#;&'!s2$Q!sR+ZeQ1pf@Q2@Q!#F_8BO3S3J!#F_'3Q3JO3S3KeS3LQ3KQ1|Q21Q25Q26Q29Q2<Q2AQ2DQ2EQ2FQ2HQ2KQ2LQ!#@2'HO2S3M!#@5+I!#6I1J!#7u33N!#@8/K!#9J33O!#@;5KO2S3P!#9T13QQ2NQ2QQ2RQ2SQ2UQ2XQ2YQ2ZQ2[Q2^Q2_Q2`Q2bQ2eQ2fQ2gQ2hQ2iQ2kQ2dQ2lQ2]Q2mQ2WQ2nQ2PQ!#8`'W!u=2X!u=,S3RQ2pQ2JQ2qQ2CQ!#8N$2sQ!#8>-Q!#7u%Q!#7k%Q2z!#5q+|Q2}!s%$~Q30Q12Q!#6w%RO2S3Sg011MS3T!s<'pO2S3UO4Q3:O7Q3;Q3?!{l$!|2%!}M%3Q1}f!|T%6S3V!|F%!|t%!}9%!}V%!s+$;!s+$<!s+$=!s+$>!s+$!s|%@!s8-A!sJ-B!s\-C!sn-D!t$-!~M&!s+$!~B&!s+$G!s+$!~+&!s+$IQ!z+S3MQ3NQ3OQ!xbw!x@7p-!wa$!xF4vQ12f1O2S3WQ!#=8+`CS3X!xP7g017XS3Y!sB:T<S3Z!sB7f3O6S3[!yNB3Q!y>,lO2S3\!y>&S3]O7S3^g00fMS3_Q2}!zCD3g00dcS3`!sx&2@O2!su&O8!z7;!#<L&K4__p!#<Z$K!vY&1Pf1Q1Sf0Q!#X&%3aQ1Qf1!t#$!}~-!#<Q$Kf0!}2&\O2f\fSO!#;R$6!yM-!{3~!{3_O5!u0$oQ1pf@O2Q2BO2g03CofBQ1cf4O1!#739CO3S3b!#73'4Q3bO3S3ceS3dQ3c!#73SIO2S3e!#73+J!#4t'!#69/000S3f!#7+/L!#7+4g!#7+5LO2S3h!#7+2i!#7+zX!#7+1Y!#7+-j!}j<!s%7g00HRS3kQ2tg00mgS3lg00nSS3m!sD%o<S3n!sR$q!s%1uO1S3oO1S3pO1S3qO1S3rO1S3sO2Q!sd$Q!s_%3qO2S3t!s4&1rO2S3uO3S3vO3g00oeS3wO!#3X'O3!#3Z+u!|}$!s+5!#9:$f8!s6'vQ12f8O2S3xf8!sE'O4O4f3!s4,!sU,!s[-4O2S3y!s[/!s|25O2S3z!s|1O4f1!tY2!ti<!sq-7O2S3{f6!sq,S3|!t$3O4!#;a'!#678!#4[A!#Kc'6Q1aO1S3}!#Kk$~Q!#4n'!#B4+!s%~!s%f3H!#^Q$!s$KS40!sKE!s$=S4!s,&2O1S43!#82'S44Q!#8w&!wY:!#:e8!wpBS!wX$3!t4+5!#:rG~!sV+6O7!tf~!y^%!#b|'8O1S47O1S48!yf$49!tV+:Q!#=@9:O!tqF!tZMh!wX-;!s}me!s}-<!s}m6Q!vM%=!t,->!t,dT!t,'8!s}-?!s}m!#hV%2S4@!t,+A!t,,!ye9!zxHg0124S4B!s7$UQ1=O3S4C!t3+DO7O8!s$1!#B8@!#WV$i2L4__x!s:%Li2M4__x!sB%Mi2N4__x5!s4$Ni2O4__x6!s4$Oi2P4__x7!s4$Pi2Q4__x8!s4$Q!#C20!s%8Qf7Q43O2!#tA+!vR$EQ1Sf1f8!#_h$PQ1kf:O2Q1k!s%'S!#u;&4FQ4F!sI%!#uD$2\!#Ov2!s+J!#Z$'!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!#E#+Sf]!#eT%oQ1pf]O2f]!#pJ'!#h\'!#fr'!#tt%ZPf^fLfSfTp,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP0O!#E<$!#F2~!#F2iQ!#E8R3eQ3fQ3gQ!#Cuv!#CSO3kQ2tQ3l!#B[0rO2S4G!s:1pO2S4HQ3uO3S4IO3Q!#B_FvQ12f3O2f7!s>03yf7!#At,!sC'3z!s=/!#AjG!sa+|!sa3!#AKD!#4I<!#:;99!#:;d3Q3`Q!#;O'!#<zY4:!t4A49Q3TQ!#Qv'!t6E!#;bD!#;,D!#:HD!#9kD!#9-G3]O7S4J!#8IV!#8A$!#89$!#81$!#8%$!#7y$!#7kB!#7^&0O2S4Kf7O2Q1Qf1!s/%m!#7Y+!#7O%m!#7@~!#7:'Q1cfPO!#c<$!#75H!sX&fMfR!#7:T!#6P$!#VF~!#VFj4!#h?&3E=S4Lg03FCS4M!#VE'O3g02YAS4NfB!#y@&!s?%2O2O3g00LUS4O!#Ta%4NfC!sL,5!#@~$PO2S4QO2S4RQ1SQ4!#W^%g01MjS4S!t9%5!sx&2S4Tg03FofCQ4P!#Wk9DO3S4U!#Wk'5Q4UO3S4VeS4WQ4V!#WkSJO2S4X!#Wk+K!#Wk+h!#Wk14Y!#Wk/M!#Wk34Z!#Wk5MO!$%-1S4[!#:q-g02Y^S4\fO!v\,A!v\%]O2S4^!tg&OO2!s~/Q1cfB!vW%!wG,Q!sB,C!vs'!u91_!#<0/!#}Q%cfD!t?%`!$#',cfE!$$i31cfF!s~%!s|1a!$#,0cfG!$$_54b!v<5!sR&!vA5c!#=tP!u&+M!u&7N!t0/S4dQ2nQ2Wf?!#|@$4eQ2PfB!s3&f!w5&]!#[S1^!sh/gfE!sU&hQ2JQ2rQ2CfL!s9&i!#fM<!#fC+!#<`U[!#:D,45!#7uGKS4j!#dM'Q4Kf1O2Q4E!#6K3KS4k!#F>$c!ue&bO2S4lO2fcfX!#dI&i2R!#v/%!#xB$R!#3T,G!#3x,!#42$!#5:~!#5:Ei2S!t{&!u4%Si2T!s7&!#y;$T!s+$!u:%I!{p,5O1Q!#3PR4XQ4YQ4ZQ!~81Q4^Q!}#24`Q4aQ4bQ!{GS!zs'Q!zl$Q4fQ4gQ!z<-Q!z5$Q!#qC%!w`~!w`e!s+$S!s+$!wJ1!w=~!w=~Q20Q4jQ!|O&Q1cfU!#?S%S4m!s5&fR!#mu/!we~!we}O4O4g03GPfC!#=M'!wy~!wy~!wy$!#F0$!#vn3x!#7G\!#bFF7!#K7'S4n!#7t+n!#HkH!#H5+4KQ1Sf0!$2`$!s7$!#Xt%!#>10!$2o,Q4l!#7r-!xH-!#3,~!#3,~!#3,~!#3,w!#MN+!z5o!#T894!#T8i!zq+S4o!#Q1E4o!#bQ$!#PzK!#P\-PQ4Kf2!#PC&2!#a@-2O2S4pQ1Qf2f3!#`c5!#O}0Kf0Q4mfb!#6}'fWO!#@B$!#7#~!#7#~12IO5O4!vB$RQ4TO2fAQ!$aV<Q1F!#R>+1KQ1MfBO:!$9g&>Q1VfC!$[_&pQ1[O3S4qO2Q1]!sx$!$[F'!sS4XQ47O1!sX&rO!$]l%[LS4s!s[?!#t+%!$SW&S4tO1S4u!sp+v!tJ'ZP!tJ@8!sX+w!sX&1S!tF@AQ1AQ!t<%xO1!sd+y!sd$Q1^!vQ$g01\XQ1!#LI$1S4z!u?@!so0{!so-P0g01]n!so-|!th@4uO1S4}!sr+~!sr&KO1S50!tRAuO1S5!tU+52!sa&MO1S53!sa=3!t<+54!x''_Cg01_ag01`hg01S7S55!wn$!$S3+3Q!s9&!uM$56!tj>B!t/+7!tb%!s`'1S58!$bw-!s['2a!sV&9!u:&pO1S5:O!~D$!s$1Q3AQ1D!s%$Pg01aTS5;!$`o$RNGg01b\S5<p,2fxfE!t+$=!#}+6!$Z}-!#{g4e!#zU%5=!s,%>!#zi,5?O!#zx-5@!u0&AfJg01c]S5BO5Q!tQ'0g03H^S5CQ3Gf9O1O1fJQ5B!}}'1N!vb00!vb'f!s{&DO2S5EQ1]Q4NfG!#R'+9!#R'$S5F!{_4!sj+i!sj&GO2S5H!sj$SfF!sd+S5I!sb=X!{G$S5J!sj&KO2S5LQ1]!u=+!s`&4Q1CO1S5MQ!$M'%1e0S5Nf0Q3kQ5M!sv'b!sn&O!s=&5K!sF1XQ2=!yJ&!sH'D!s/'GQ2sQ5MO1O3!s$%S5PO3S5QO2g01f7S5RO3S5S!u=,!$;3$5TQ1VfGf1O2O3!#8r$i2U1rpB112U!u4$!$Eu&5!$]@%5F!w%&5I!z'&!sI,!$DT%5I!$8i%!s$1i2V1RpB012VO2fB!tZ,EQ!#6R?FQ!#6?%Q!#6:5FQ!#5j?FQ!#5W>FQ4yO2Q!#4v3FQ4{O2Q!#4E3FQ4~O2Q!#3z3FQ52O2Q!#3W3FQ54O2Q!~f4FQ!~S$!~F1FQ!~8$!~0:!se/G!v/?G!v/AG!v/@G!v/:G!v/:G!v/:G!v/:G!v/:G!v/7G!v/=!#57-Q!#52,!#3Z'IQ5AfNQ!#3n0Q!#3i$=O1O1!sC&!#3i4!#3Q'K!#3Q+=!#3Q&U!vP1!#39'J!sL+S5V!sJ2!~q'=!~q,5MQ!}B+!}9%K!}9/!}47U!|i&U!}4'V!y/-!sI%V!sI&V!}48!}/+0!w$,I!y_?J!y_AJ!y_@J!y_:J!y_:J!y_:J!y_:J!y_:J!y_7J!y_>!sc/K!uhAK!uh@K!uh:K!uh:K!uh:K!uh:K!uh:K!uh7K!uh;!|GDMQ5AfR!|G9A!|G$R!|GCOQ4]O2S5W!|;:NQ!#l$'5X!|;:A!|;?O!|;C!$U=%5W!|;'X!x\-!sI%!$EZ%5X!|;LM!y4AN!y4@N!y4:N!y4:N!y4:N!y4:N!y4:N!y47N!y4<!sa/O!uG@O!uG:O!uG:O!uG:O!uG:O!uG:O!uG7O!uG9!{SDQQ5AfV!{S9E!{S$V!{SCS!#8t+E!#8t&Y!{_:!#s3+S5Z!{_:E!{_?S!{_CY!{<&Y!{_'Z!xG-!sI%Z!sI&Z!{_LQ!xw@R!xw:R!xw:R!xw:R!xw:R!xw:R!xw7R!xw:!s_/S!u#:S!u#:S!u#:S!u#:S!u#:S!u#7S!u#7!zvDUQ5AfZ!zv9I!zv$Z!zvCW!zv,I!zv'[!zv:V!sL+S5\!zv:I!zv?W!zvC[!zS&[!zv'\O!zv3\!sI&\!zvLU!xW:V!xW:V!xW:V!xW:V!xW:V!xW7V!xW8!s]/W!te:W!te:W!te:W!te:W!te7W!te5!z<DYQ5Af^!z<9M!z<$^!z<C[!z<,M!z<']!z<:Z!sL+S5^!z<:M!z<?[!z<C!$$Q%5]!z<'^O!z<3^!sI&^!z<LY!x=:Z!x=:Z!x=:Z!x=:Z!x=7Z!x=6!s[/[!tK:[!tK:[!tK:[!tK7[!tK3!y`D]Q5Afb!y`9Q!y`$b!y`C_!y`,Q!y`'_!y`:^!sL+S5`!y`:Q!y`?_!y`C_!y=&!td'5`!y`4`!sI&`!y`L]!w{:^!w{:^!w{:^!w{7^!w{4!sY/_!t1:_!t1:_!t17_!t11!y+DaQ5Aff!y+9U!y+$f!y+Cc!y+,U!y+'a!y+:!#oc&O2S5b!y+:U!y+?c!y+C!%6W%5a!y+'b!y+4b!sI&b!y+La!wa:b!wa:b!wa7b!wa2!sW/c!so:c!so7c!so/!xPDeQ5Afj!xP9Y!xP$j!xPCg!xP,Y!xP'c!xP:f!sL+S5d!xP:Y!xP?g!xPCc!x,&!z6'5d!xP4d!sI&d!xPLe!wG:f!wG7f!wG0!sU/g!sU7g!sU,!wtDiQ5Afn!wt9]!wt$n!wtCk!wt,]!wt'e!wt:j!sL+S5f!wt:]!wt?k!wtCe!wQ&e!wt'f!wt4f!sI&f!wtLi!w,7j!w,,g03J0S5gg01DWS5hQ3Gf_O!%2C$:O1S5iO2S5jQ1RO2g03JRS5k!so$2Q!s<%3g03K5S5l!s6&!~\$lQ!sp%`O1Q5iO!%,D$Q3<Q!sc,!sF$a!sF-!x`EpQ5Afu!xC$S5m!xc-3<Q1>g03KRS5n!%4,$!#sD:!#sJ'!s+$!#r}-!s$/S5o!#o]%p!t'%Q5n!uL,dO1!$`u%RO2S5q!t>6!#tM1!#t_-AQ!#tJ$!tH;r!tH&s!s{:AQ!#tv2t!sX&un010!s#$20000S5v!s701!vZ&!{w>r!{w,d!{w'w!{w:q!sL+S5x!{w:d!tq$!{w:r!{wCw!{T&w!{w'x!{w4x!sI&x!{w6S5y!{z-1!z70b!z7/S5zQ5g!s@&c!xK&S5{!zt%!zq,!s7$3!xv${!{Q+q!{=6e!y7-!{=EtQ5Afy!{=&|!{=3Q5nQ3=O1Q!zI-!{I$5sQ!x`3!x]2y!x]Cv!x],h!x]'}!x]:u!sL+S5~!x]:h!x]?v!x]C}!x:&}!x]'~!x]4~!sI&~!x]760!x]<f!wW/S61g01m7S62g01mXS63g01n`S64Q1Ofxg01ofS65fsg020jS66Q!$g-$12Q1M!s/%fv!s7'cfgO1!s;&u!s-&t!sC&3G!sC$2sQ12O!#{K'O3O3g021GS67!s0$2NS68g023QS69O4S6:O3S6;g024Ug027mg025]S6<!%+\3!s%X3sO1S6=O1S6>O1S6?O1S6@O1S6AO1S6BO1S6CO1S6DO1S6EO1S6FO1S6GO1S6HO1S6IO1S6JO1S6KO1S6LO1S6MO1S6NO1S6OO1S6PO1S6QO1S6RO1S6SO1g03L0g02;ES6TQ1`O1Q!uH%6SO1S6!#G7&6VQ1R!tx$r!sH+!s%+6UO1S6WO1S6XO1S6YO1S6ZO1S6[O4S6\Q3kQ63g02<MS6]Q5Rg02=US6^g02:=S6_Q6[Q6TQ5i!{/$6`Q6TQ1RO1O4S6a!sd%Q!s_$Q6^Q!sU+1l!sU%b!sU/cQ2sQ63O1O3S6dO3S6eg014=S6f!y/$!%I2,v!uP%g!y&$AQ!%It-3CQ!%Ig$zQ1]!%H,$!%IW&Q!%IK+Q!%IF$Q3Gfi!y_$!{O%JO2i2W1z!s3$WffQ1^Q6g!#=B&M8S6hQ6gO1O6!tE<yQ1]Q1^g02EGS6iQ65ftQ!{X8w!{X,h!{X+v!{`1!~c&!{X7Q67O3Q68Q!{I%jQ6VO2S6k!#<3$6l!upB6iQ6jQ6[O2!ut/eQ!}j&Q6:Q6\O4eS6mQ62!x5$;Q6aQ6df!$cn%!si$:Q6`O!s1+!x;&2S6nO3!sr1a!sr$o!sr-!x^+!#B=%!sl+bO2Q6nO3S6p!sj1cO4eg02I<S6q!sl%O2S6rO6O6O6g02I]S6s!sU+!z;&\Q6eO3O4S6teQ6tg02JdS6u!sB$!t&$yQ6jO3S6v!sX'c!s/'!{#+\!zY/wO3S6xO3S6yf0O4Q!tA%y!vm$yO4S6zeQ6zQ4O!#7T%1Vfu!$1S&Z!#?@$6{O2S6|Q!%QI1x!{=%!#9$1!sf$5OO2S6~!sX$c!zr$1O3S70!sM3DO2S71Q1]fw!sH%2!sH3GO2S73Q1]fv!sH%4Q23O2S75O2S76O2fqQ4OQ70Q76fp!s1$2Q75fo!s1$4Q23fnQ1[!$uI'!t,+!uF%!{Y%u!{Y9x!{Y,i!{Y+w!{a1!}J&!{YE77!{Y%78!vN1!vD%6iQ77Q6<Q6WO1S79!%yb&!sL'!vC$!sL-XO1S7:!sL43!sL1YO1S7;!sL&2!#_c'S7<eQ7<eg02L2S7=Q77!}x&!%_c$2M:S7>O2S7?g00I2S7@Q12Q7>Q1ZQ6VO4Q3kQ7?Q!s=,bQ79!s=6fQ7:!s=6iQ7;O4Q2sQ7?!vQ,S7AO3S7BeS7CQ7B!zP$!#>8&1MO2S7DQ1SQ1MQ2BO2S7EO2S7F!#?&-fyO2S7GQ1Sfy!#@i&!$D3$6Q2!$=g$7HO1S7IO2S7JO2S7KO2S7L!#?o/1cfj!~t$7M!t>$!s5$!$Zp$7NO2S7O!tB0xO2S7PQ1SfxQ2\O2S7QO2S7R!sK0wO2S7SQ1Sfw!#E4$7TO2S7!#A803G!tG'VQ!%Ye$!tG,WO2S7X!{a&YO2S7ZO2S7[O2S7!tC$]!{V$DQ7Ep,4HDC0!$pO9yO3S7^O!$pO&jQ7^O3S7_eS7`Q7_!$S_0!$SY-9Q!%v#'4Sf}Q1cfp!t|%aO2S7!%ky,4Sf~Q1cfq!sE%!#W+%!$kX'4Sp+01@Q1cfr!sH%dO2S7e!$O;0S7!%Ij/!s\&AQ1cf!%p'$7g!$my37h!$my57gO!$mu27i!$rh4p+01!ym$j!u?+p+01CO2S7k!u6/p+01DO2S7l!u#3m!u#/p+01E!tp5n!tp5!sP$!tr5o!$WT0\p+01!$D6,x!u{%pO2S7q!t~,GO!$s,3y!sP%r!s@+4Np+01I!sH,z!sH%sO2S7tO2S7u!uO1v!$s<8{!s]%w!$s</|O!$q85!%Fm$7x!vP3y!$s?2~!$s?57z!$s?8~!s{%{!vW3|!$sBX!wM%!u35p+01!$uL/S7}!$[52!wE+U!se1p+01V!s`/~!$[]+!|:'p+01W!t6&J!uI$80!|@8X!sK&K!t[%!s{+81Q4iQ2CfO!$t0$82!$\[$!s%%Q12!s%E!%4S0g02NBS8!&-#$2N!#;I$`O2S84Q4GO3S85!%4h%!sJ$Q84Q3tO3Q4IO3S86!%4h3S87!%PLD!%3k${f<!%4e,!s2/!%PB,S88f<!sj7!%4a%4!%5m%<O2S89!sn2<!%6>59O2S8:f5!tI9S8;O4O4S8<f1!tD><!sy0;O2S8=!sm1>!tM43x!sH1?!s51@O4f!t5<!t;-:O2S8A!%Qz-!sn1BO4S8CO4S8D!%7[E!%H3bAQ!%R=%8E!$ar&8F!$ar'!%FuL6Q4!sn$!sk+GO8S8H!%7yY8F!$dY:>O6S8IO7S8J!$d__8E!%K00!%NR$8K!u6+L!%:+\!u1:?O6S8MO7S8N!t&Z!xEF!u8-O!tW;@O6S8PO7S8Q!tW}!yv+4!$KZ$8R!%=|&!w^AR!yk-!}N$S!%=NK!tdA1!s+$3Q34!s/$6Q8SO3O3Q3TQ!%Mj+5Q2?!#5\$T!%?{I!%>k~!%>kY!$u3E!uU+!%>v2!s$%S8U!%?%kQi2X4__x9!s4$Xi2Y5__x1!#>o$Yi2Z!s5$!%lN$Zi2[!s5$!#V3$[!s+$Ki2\4__p!s:%\i2]4__p!tU%]!#<%P1n!#=A$!#9d$V!#=&&W!#Ir+!z1$Xf=O2S8YQ1Qf<!#7W$Z!sI,!sb$[f@O2S8\Q1PQ8[fBO2S8]!s3%Q1Sf<f;O2!#>W%^f6!#T2%!s`$^!%l5%Q8[!s%'VQ8V!s\$!&>>0!s+e!%R9TX!s+$Y!s+$Z!s+$[!s+$K!s+$\!s+$]S8_f0Q1Sp+01[!#M9$8`!s6&\!#B'+[O2S8aO2S8b!#NZ$p+01N!#M<&8c!#C</N!#3+$d!s5,!st$!sn$p+01]Q1T!%CVHMf8p+01Kp+01Pp+01Qp+0!#Cx$W!#N,$1!%CnRKS8!&+N$6i2^!%3`%!$rZ$^!$rT,!$tR~!$tRoi2_!u;&!$va$_!s+$!uA%IO4Q4OQ7LQ7\!s/$GQ7KQ!#P}5!$}^37bQ7fQ7hQ!#Np17jQ7mQ7nQ!#M<17qQ!#Ks17wQ7yQ7zQ!#J5R!#I[4!#I3-81fK!#H<%fQ2CQ82!%1~0!yu'O2!s0$!y?$!%&Z/^!v[-!$z#~!$z#t!xH0S8g!x76!#P0$7!}I$h!#P++7!&0=+7J!#L,+i!s/'j!#Ot/7I!#Op38k!#Op/!sk,!#Oa%8l!yZ6!t[&dO2S8m!t[-g!#M{7BQ1cft!#3?$nO!%#O1S8o!#W:5CQ1cfu!sY%p!u&5q!#Qt58pO2S8r!u53s!#W=8DO2S8t!#W=/EO2S8u!#Py2F!u#5v!#W:2!&N`48w!#W:8GO2S8x!tr3y!#W=5IQ7sO2S8z!to,I!#W-4!#V,$8{!#W-1!$h_,|!sH%|!u=5}!#W$8!#K-%~!#W$/~!#Ts9@!sS$90!t&291!#W'1p+01A!#W-592!#W-7!sU&O2S93!vK294!#W1\G!u<:H!t9%5!|N+96!#W4;WO2S97!y<3!&8+-98!#W78Y!t<&L!t<%9!|:8Z!sK&!$L4$9:!s~/;Q!#5o'8ifR!#6&$9<!#W@-!#WCXQ!#V{'3t!s/&4H!#W/,u!#kD'!#W'19=!#W'1!#T~98?f<Q8>O4S9>!#V8/2Q8CO4S9?!#SJD!#Q\D!#PzD!#P=D!#O[D!#NL[!#OM9AO6S9@!%@9G!x+%AQ1:!y4%A!#N2n8S!#N2+9AO3S9BO!#KK0!t3a!#RV$S!#Nn~!#Nn~!#NnG!#QX-7HO1O3!#N~?O8S9C!#O$l!s+$X!s+$Y!s+$Z!s+$!#N]%!s+$\!s+$]i2`4__p!t&%`!#3DS8WQ8YQ8ZQ8\Q8]Q1PfDQ1Sf5f<!#Md,<!#Md%=O2S9DO2S9E!#Mg$!#N]$!s=$FQ!s%+!#OW$!s<$GQ9GQ1Sf=!#?t0!s+k!#N+y!s+$`S9Hf0!#8|+`O2S9I!#F;%!$[X$S9J!s6&_!#96+^O2O2S9K!#N?+Q!#N?&9L!#:J/!$W;$9M!s5,!sq$!t-&TQ1M!#N=F!tj$f9p+01Np+0!t^%Tp+01Up+01Z!#N?'4HDC0!#NFRMS9N!{%$6i2a!#L1%!#G?$a!#Fg,!#Hw~!#Hw~12^i2b!uM&!sa%b!s+$!uS%!#NX&OQ7[!s/$MQ7N!#NX~!#NX~!#NX&Q!#NQ68c!#U\0K!#NL~!#NL~!#NL>!x$~!x$~!x$9!%iyr!&PlN3I!#n4+9O!#>?,9O!%jVI9P!&O}3!&]L$Q1Sf!#6'$!#823KS9Q!#76&!#]X-!zw~!zw~!zwPO4S9RQ4OQ7RQ7Z!s/$PQ7Q!#48~!#48~!#48@bp!#bd&Q!#[Y~!#[Y~!#[Y?9S!#46~!#46~!#469!#EDG!&7N76=O2S9TQ3v!#QF5U!&RqK:!#~m+:!#}n,9V!$%N19W!sQ+!sm74Q8AO4!si/!t$,z!t$1X!&8&0!tb>8:!s`1Y!t02!uB<|!sM/O4S9ZO4S9[!#Scf!&OB[!#~c<<O6S9\!#Pfa!#~`$!&9Sb!tp:=O6S9]Q!&PP]4:Q8IO7S9^!#RP~!#RPy4D!#Qj8_!#Qj}!#Q^/!#QMK!&JQ&:!#>B&Q1Qf8!&KA+nf<O2S9`Q1Qf;f9O2S9aQ1Pf?Q1Sf4!#xT&PQ8XfAO2S9bQ8X!s%&!t#%;O2S9cQ9cQ1Sf;!'/[0!#QC~!#QC@!#x=09df0Q8`!#Q4+\O2S9eQ8cQ!#wW-Q8ap!#x`$!#P6H\!#wO$Jp!#wT6!#P$QHS9!'&\$!#BI~!#BI~!#BI9Q4OQ7UQ7Y!s/$SQ7T!#BF~!#BF~!#BF@`p!#~#&R!#OS~!#OS~!#OS~!#OS~!#OS~!#OS0!#:I,]!#NZJg!t=&3a!#NL$1l!#NL8h!#^\-[O2S9i!yi~!yi~!yiK!~z&XQ23!s/$VQ7W!~z~!~z~!~zB1SQ3Gp!$2Y,!s5,p+01L!#36~!#36~!#36~!#36~!#36RQ9PQ!#X{,!x'+!x7~!x7~!x7RO4!$h^%S9j!$he/!$>L%g02OTS9kQ65fv!$hg8y!$hg+jO1!$h|0!$q_'!$av%!$hg5S9l!$hj09mQ6SO2S9n!#pa$9nQ2B!#E~&!$b~'9kQ9mQ6UO2S9o!sO&oQ7J!sO;WO2S9p!sO&p!#_#'!sO5XO2S9q!sO&q!&k=%!sO7YO2S9r!sO&r!$~C%!sO7ZO2S9s!sO&s!tI'2!%Y5/S9teQ9teg02PXS9uQ9m!$iz&3Q1!sG$vQ7@!s4%Q6SQ2B!$iB$!s=0UQ7J!s=6WQ3IO4S9w!s@4XQ2\!sW6YQ1lO4S9x!s@4Z!sq&yQ2sQ9vO1S9z!x<1{O2S9|eQ9|Q1[Q23eQ23eS9}g02QaS9~Q65fw!y`9z!y`,k!y`+y!yh1Q3G!sC$!y`7:0!y`0Q9zO2S:1eS:2Q:1Q4Og02RjS:3Q1Of}Q65fx!tW9{!tW,l!tW+z!t_1Q3G!sC$!$pzC:4Q7@g02T2S:5Q3<g02U8Q!%#A%X!&,g$3S:6Q5RO4S:7O4S:8Q23Q!$}R4{!yA$:9!s>$!&Ap$Q!sG$!sJ-|!sJ%:!t&+2!&sA'012WS:;Q!&]~':9O2S:<!sl&:9!sZ2S:=!$l#9{O3S:>O!$l#&lQ:>O3S:?eS:@Q:?!#8gA8mQ8oQ8qQ!$9[18tQ8vQ8wQ!$8#18zQ!$6s18~Q91Q92Q!$5+R!$4O4!$3|-!$30-!$2{R!'57%1QAS:AQ4I!#`M,uQ4G!#`B%!#`D/:B!#`DK;Q3{!#`/1:Cf!sXA8=O4S:Df;!#_$,;!sR03x!sC3!t+,E!#`DC!sr'8A!s`1FO4f4!tB=z!t_>8:!$ao/;!#`c/:GO4S:HO4S:I!#`fd!#`D<9]O7S:!$5je!#^:D!tS;OQ8MO7S:K!sgZ!$]WF!&G3':LQ8PO7S:M!#^aC5!#c9_!$^x-5!$d{,:N!#aZd!tGL4!'/?,:O!s}d!$9T'B!s}-P!#blM!u/G8!$]d@:Q!$5b~!#RH$!s+$!#b|&B!$5TUQQ1Rf9O2Q9c!#R~$S:RQ9`Q9a!#b^%?O2S:SQ9b!#Aw'f6O2S:TfCO2S:UQ:T!$5L+!$5B%!#BE$E!$5Co!$5=f!$576:V!$T<'_Q1!'io$p!$TI$lO2S:W!$5D+!$54&]O2S:XO2S:Y!$57+!&xN&S:Z!$57/PO1O2S:[!s5,!st$!t1&!#cyH_!$\M'Mp!$\C&!$59+Y!$5,YKS:\!zL$!#Rb~!#Rb~!#Rb8!#@y~!#@y~!#@yc1!#z@,86!#z&2:]!#@dK<Q3{O4S:^!#@g0_!#@g?<Q89O4S:`!$yN/:a!$z+18:f!$}U9S:b!#@j59>!#@C/!${b1z!ss28BO4S:cO4S:d!$NA~!$NA~!$NAM!$M~C7Q3TQ!$Mnp33Q!$M`S!#?0f!#>SD!#=vm!u`%8!'S>,!'GD$:eO3S:fQ3`Q!'FB'!#><:g!$Lx~!$Lx:!#>BW!$Lp;6!$Lp/6Q9D!$sL&!#>05^Q9E!#Q`1!#>=~!#>=U!$LT<:!#lv/_O2S:iQ:WQ:YQ:ZQ!#=S:T!#=Vo!$r}SLS:j!yf$!#d%~!#d%~!#d%;!#XC$RO2S:kQ6hQ:9O1S:lO6!#`S+1^Q6iQ:4!%L_$:m!%d[&!#Y&%m!#Y^3S:neg02V>S:oQ:4Q:6O2S:peQ3<p-0g02WCQ:5Q3<Q:7O3S:qg02W`S:r!#]+$:4g02Xd!sI0sO4Q!ss&sO2!%dH,101S:teQ:8eQ1[O4g02^dS:u!sq'Q!#az$!sr$O2S:vQ:7Q2sQ:!%Q6$:wO4S:xeQ:xQ62Q11Q11Q7>Q1!u=$yQ13O2S:zQ:z!sl$yQ13p-0f0!sM+p-0f1g02_mS:{!%g1%7@Q1>Q13!%Sh%!%QK$~!#_O7p+01B!#_R+rO1!s>,A!s1,@!#_X+rO!#_XF|f1O2f0O2O1f2O4O2i2c1yi2d1si2e1kn200112c00012112d12ei2f1ai2g1n!sD&f!sD'c12gpB012fS:}Q7@!v#%Q7@!uz%!#`Y$O4!%[9+S:~!w'$zO1S;0!#`V%::!s+$!vD6f0!%[v-!#`7';1g02a2S;2!sY&!#`q&Q1TO2S;3!sy$!s]%p,3Rdc!#`;9|O3S;4!#`;'mQ;4O3S;5eS;6Q;5g02@8S;7g02bHS;8!%c6'!ta'2S;!+E-$!{O%!#:D,;:g02B2!#gC%;8g00k1Q1Qg02bb!sn,!s^'!tl%!sd,;!sI4;;O<S;<!#G{A!$vD%gO2S;=!$p}+8!#mG%1RQ!$t}/000S;>!$v'5DQ1cfv!tZ%?!$pq3;@!$pq5;?O2S;A!$pj1;B!$v'8EO2S;C!$v'/FO2S;D!tu'!%Jc2;E!$uy2!+D=3S;F!$uy8!+DC3S;G!$uv5JQ8{O2S;H!tb,J!#4}%RQ8|O2S;I!s4&!$uj$LQ7xO!$u[2;J!$u[8!%L6$;K!$u[-p!$uF&!ul&!$tI/!ss$L!$uL5B!$uL5;M!$uL;B!tG%N!uy3O!$uL\HO!$uL8!&H[%!u3'P!$uI;XO2S;QQ!$uI1YO2S;R!sf,S!$uL29:O!$u86[!$T6-S;T!tR/U!#zo/!+/8_:eQ3`Q:e!#H@'!+-u9;:!+-u&!#<C,TS;!+/%-!#>V~!#>VuO!'AD$IS;WQ;6Q;5!#46A;=Q;>Q;@Q!~^2;CQ;EQ;FQ!}72;HQ!|F2;KQ;LQ;MQ!zfS!z45!y^/!x~1!#o-UQ:AQ3u!#o%/3t!#o%6;X!y|+!#k[f!#k<~!#k<+!#juD!#j%D!#Px~!#Pxw3!#gpCS;Y!#gn~!#gnh!#g['!#gQ$:U!%DV3Qf;Q1^f;Q8^O2S;Z!$K7~!$K7K!#g=<;[!#g='!#C`$Q9JQ9KQ9LQ!$t[:!$tUI!#Or'!$tX9!#OkPJS;!#fC~!#fC~!#fC>!#86~!#86~!#86c1!%4;4!%3~&4HO3Q3u!$a]4;!#fY>:^!%am16O2S;^!#eP/;_O4S;`!#f^':af5Q!#ee7!#fr2!#fS%=!+4<-S;a!$#Q13!s^:!sd&A!#g9:O4S;bO4S;c!#fK~!#fK~!#fKs!+&~'!%4-g!#|j%}!#{k'!#<Nd!tDL3!tDM!#~,K4t!u@MP!#=8H!#fl$!%_n44@O3!%4~?S;d!#g$~!#g$~!#g$-7O2!#fn:;Z!#_L,1^f;Q9D!#QI2!#=o~!#=oC!#fo<;ef0Q9I!#=kfQ!#=U$!#=nqKS;!$b8~!$b8~!$b8>9Q1^Q::!#f[$;gQ6hQ::O1S;hO6Q!#c2@y!$C[8|!#c/+mO!$C[&!$Cp%!$EQ'3G!sC$!#c%C;iQ6VO!&S<$!#a40S;jeQ!s&'6qQ:zQ:}O2S;kO6g02dYS;l!u4&;iQ3k!sG$~Q;0O3S;mO3S;neQ;nQ1wQ10!#bb%oQ;mO2S;pQ1UQ;og02e_S;qQ1Og02ffS;rQ6=Q3=Q3kQ3<Q5R!s/,2sQ3<!u@%S;s!u\$?Q7>O1g02h8Q6[!ud&!s;%!#>d$tg02i=S;uQ5@Q7AQ9{g014[S;v!vu6}!vu,n!vu+|!v}1Q3G!sC$!$I'6;wO2Q:wO5S;xO7Q!uy%ydQ;yg02jIS;zp,2fxQ1OQ!u]%;sQ;t!te%Q:w!$Hz+!t_'~!t_,o!t_+}!tg1Q3G!sC$!t_8{Q67!xW%Q5@!&W_%5@!,3%&=Q5@!,3%$;|p+01AQ5Bg02kTS;}Q6TQ5tO1S;!tS$7>Q6<!#dO$!s4,!y@&1S<0!s<-sO1S<!sM/tO1S<2!s7-uO1S<3!s7,3oO1S<4!s7-pO1S<5!s7-qO1S<6!s7-rO1S<7!s7-!tE$8!s7'b!s/'V!sI,6?!u4,[!s=-A!s=,`!s=-C!ub/6D!s40E!s40F!s40G!s40H!s4'g03MYQ4MQ7:Q79!'Ml$!s<$NaQ2Gg03OiQ7;Q79O2O!vK-6K!su0L!s40M!s40N!s40O!s40P!s40Q!s40R!yT%!|C$3!s$KS<9!s?;:Q2sg02l]S<;!#3W$6ZO1S<<Q!$T12SQ43!$Tb5UQ1XQ41O1!sB+!$UF7!&_h$42!zA%=!sS,!$UB&9y!s\31rQ!sO-!s=,!#lj%!sB8s!s=9t!s=9u!s=83o!s=9p!s=9q!s=9!u393!to96=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=%!$]N0!s$cS<>Q3kQ:5Q:6Q2sQ:5O1O3S<?Q2s!#}X%:5O2O1S<@!sF'Q3!#}s$zQ7>O2S<AQ7@!s4%Q:~Q6[!&Jt$<A!sp%BO9S<CQ6y!#yD&wQ11g02mcS<DQ10!&S&$2S<EQ7@Q!s9,Q!s[$O4S<F!#y9$<Eg02nlS<G!#<B+3!#<E&!#>2,Q!#>,$;{!#=6&<HQ!&T9&8Q<FO3dQ3>g02omS<IQ14!#{N$4!+|b'UQ14f2O1f1f0!&XQ&g030KS<Jf3f2O2Q!s/$1O2O3S<K!#IH$!&W6%<J!'^>$!s/%0O2!sh&4f3O1!sA$!&eT%S<LQ<K!sB&4O1!t$$!sB&g0315f2!tO%f0n20!$&Y&12!s-%0i2h2b!#}I$hi2i2b!&'0$i!s+$gS<MQ!uR4<!#K&$h!s+$i!s+$gS<Nf0Q1=Q5AQ1]Q5@O1S<O!#{y%5@!#}S&Q<J!sK%O!s1'<OO2O3dO4i2j1!#GG$jS<Pf6f5f4f3f2Q6fQ;oQ;m!s+$!#Di&65f|!$&q;!$&N&!&LD$Q!#AM/!#C6'3G!sC$!#FhC<Qf0O3i2k1l!v2$kS<Rf1Q;q!yT6<HO7f0O6ON!'iU031YS<SQ<Qg032^S<TQ<CO1S<U!y/%PQ!'eO&Q5Nf0g033bS<Vg034jQ7Ag0362O2S<WQ<UO2O2Q5RO3S<X!&V#%!&kY$~f!{d$YO3S<Z!#P',U!tP%75S<[Q1Op+01BQ<QQ<CO4!&o%7|Q!#C_$B!&o+$<\!&o+,!&W7$!u>$89S<]!u>&^!,YJ$39;S<_Q<Q!se$g03:BS<`!sJ&aO3!&o%%O2!$ee'V!''P1<SQ65f}!xH<A!xH,q!xH'!x`-!#Fz'3G!sF$!xKEbQ!wK0!vr1!t$$!}U'c!vr2Q!vm+CQ<b!vm=}Q5A!sL%!vm%d!vm5bQ!v`%Q<_Q<b!sy&!vN9!&t/C~!t=&D!t=&e!'&--u!s@,!&sP<!w-%!%xV'r!#~l$S<!'%_2HQ1]Q7!'-k:r!&sE=!t0$!&sHA<!'%U%<fQ7eO!$s`&!sA$7!'-f%7!'-f6S<gO!'%s/!yn,!y?%!yq;C!yq,s!yq/B!z<53G!sI$!ytEh!ytCB!}k%iO3S<j!yw<EQ<h!yw<!uL%!xc%E!xc&k!yz5h!yz/h!s|&!yz3!vI0A!vI<D!vI,t!vI/C!vT4Q3G!sI$!vIElQ<Uf1!vI51V!#;h$S<m!vR&C!s5%nO3S<o!vR<FQ<l!vR@A!vR&F!vR&p!vR+!&et&<l!vR/l!s|&!vR1!}FC!v5%!t8%H!t8&q!}I4H!}IFE!}I,!$7Y$<rO2S<s!}L7;?!}L:v!}LBE!vz%t!}O?sO2S<u!}R$sQ;A!}R1;?!}R%;?!}R8v!}R0!z%+C!z%<F!z%,v!z%/E!zL5!uU%!z%FwQ<Uf3!z%86!uv%x!v,&F!#8K&y!y~<I!u9&D!u9<G!u9,w!u9/F!uD4Q3G!sI$!u9Ez!{A@D!z/&I!z/&{!z/+4!{A'z!{A/z!sS%!{A3!v=57!v=%|!v=&!'}'%S<}!v=<J!v=&E!v=<H!v=,x!v=/G!xs53G!sI$!v=E~!v=@E!v=&!+'H$S=0!v=+5!v='~!v=/~!sS%!v=0!~VGG!t6&L!t6&1!~V4L!~V@7t!~:7!$;S$HQ!&fi'=2!~K:z!~KBI!x<$=3!~K87!~@$7t!#3|%=2!#8p+!~H%=!$WV%=2!~H7=4!~H0!y^29!tH%5Q=3O3S=6!yU<M!yU&H!yU<K!yU,{!yU/J!s1,I!yU,{!yUG=7!yU@H!xE&M!xE&8!xE+8!yU&=7!yU-=7!sS%!yU1!u[/N!u[&I!u[<L!u[,|!u[/K!uf4Q3G!sI$!u[E9!u[@I!u[&!+#i$S=:!u[+9!u['9!u[/!%~P$!u[/!|0GK!t4&P!t4&;!|04P!#;`EMQ7{O2S=<!|==L!$Hj+==!|=:~!|=BM!#F0A=<!{w&<!|B'=!|B4=!sI&=!|B8>!#;d0!y6'P!y6&K!y6<N!y6,~!y6/!yY6!u_%!y6F?!y6@L!x$&Q!x$&@!x$+<!y6&!u&%L!u&<O!u&+p!$M6$!uE4!u8-!%Dx%@!u0HA!zW/!tt&!zW/!uI:M!uI&!'~{$S=B!uI+=Q1]!#o>$=C!sH,O4S=Df0i2l1x!w}$l!t$0!sf3!v1+M!v1<P!v10A!v1/O!x[5!v1%A!v1HEQ;~!v1+E!u:%2sQ<;O1O3S=F!v9BN!v9&S!v9&!#P}+>Q!v1%!s@%O4!|+%ef0O1Q=DQ<MQ!#[_'uQ=C!#[W&t!#[W2u!#[W'=C!#[W%!#[R$!#9'&!#t4$t!#t4,tO2dO3Q=CO!%>%$>!t-$>!u:;P!u:&U!u:&H!u:+@f0!s?,O4i2m1b!x?$mS=If1Q5uf0O6!s~;O!s~&T!s~&J!s~+?!#4r%!s@%O4g03;ES=K!#5mCQ!sy&!'}p$S=L!#5m3V!#5mES!$Tc/!'}j$=MO2S=N!#6#<!&|'/S=O!#6&8!sH'!#6,>!'~GB=N!#5b%N!#6,&O!#6,3O!sI&O!#6,7P!#6,&f@Q4O!}31!xL-!vQ&U!vQ/!+S3N@O:S=Q!u{,1Vf@!':K$=R!w4,!$Xq0!+vB$=SO2S=TO1S=U!ve/!sh%GO2S=V!wA,Q!sb1WO1S=X!s]5KO2S=Y!wN,DO1O1S=Z!wQ51Vf!#V^$=[!wZ&R!wZC!,sU%=T!wZ'W!wZ4!+4#%=W!wZ4S=\O2S=]f0Q4OQ=QQ=\g03;_S=^!w5Mp+01Pf@Q5QQ3>f|f8O?S=_g03=4S=`!u}+1gQ5MeS=aO2S=b!#6^/P!#6^;S!#6^/D!#6^-R!s1,Q!#6^/D!#6^Eg03=RS=cQ<:Q=a!v'$1!xF$LQ4!$t6$!xI-3O1S=df<Q=aO1S=eQ1wQ1>Q=dO2O6S=f!x'&=bQ=dO3S=gQ!um+AQ1j!um%hO2S=i!um0Q!um<T!um0E!um/S!ux4!~<,!umDQ!uh&h!uh+g03Q1S=jQ2G!~,%1S=kf=Q=hO1S=l!ua'k!ua%m!ua'iQ=kO3S=n!ua,B!'EL%5J!-9Q+5J!#8@$!ux$oO2S=p!ux0R!ux<U!ux0F!ux/T!y55!ux%F!uxNo!xb,!sc+O1S=qf>Q=oO1S=r!ur'q!ur%s!ur'pQ=qO3S=tQ!'HC-C!#3g%u!#3g+U!#3g/!,%_%S=vO1S=wO3S=x!#30/C!#3g%y!#3g+T!sb/S=z!#>:${!s]3KO2S=|!uB,G!uB%}O3S=~!#3j5!#[z$>0!#3j%U!#3j4S>1!#3m0v!#3J%!'\b&=zO2S>!#3K$>3!sO-z!sO&z!#3s%S>4O2S>5O2S>6O2S>7O2S>8!#>>%!}%/U!uc-3S>9O1!sH$UQ1>!#dC$!vt%VQ9!#z5$>:O!$DZ$m!$t^%=v!yH$!u\%!$tR$!sJ+W!x<'wO2Q>9p+01BO6Q=uf2O6S>;Q4OQ={Q>7!tg,!{{&!u_$<O1S>=!t^3S!u,/!&aP$>>O1!te'S>?g03>VS>@!tg$!s|$1]Q><!v=$!$sb$>!w=%Q1]O2S>A!uA'z!uA'2f0Q>>!u<'S>B!$v18!v8$O3S>C!#C-&!vi$Q>CO3S>DeS>EQ>D!$tTG9:O2S>F!$ov+;!--11!uo&\!uo&OO!':o/!s+%S>G!$tm5]!sY&!%C?$>!$s04>I!$p=5>!$s-4>J!$tm8^O2S>KQ1}Q:iQ!$o+1`!tr5L!$tj2!-3;4>M!$tj8a!tb5N!$tj5!&{Y0!'^d&>!%\}%!sH$O!&kq2!x:%!v@$PO!&kt0e!sK0W!sK%Q!uO5R!$uB7p+01X!sZ%S!$uE2YO!$sA8ZO1!t,5T!$uT5[!$uT5>U!$uT;[!s~2!sU$V!$uQ\a!u6:b!t6/S>W!$uQ:2!se2p+02!{<-S>X!&kq723!t6&f!t6%!|6524!sH&g!|61S>Y!$uY/12Q1!+yR?!$T9>g03R9Q1!$T5$7O3S>ZQ39Q>ZO!$uj@!wn$!$Sr%S>[!tS&1UQ12Q4!,$1%S>\Q>\O3!wk$!$Q/%S>]f0!uN&jO1p+027O!sz%!&Gt~!&Gt~!&Gt8>^Q><g03R\S>_Q=zQ!#6FF>FQ>GQ>IQ!#4U1>KQ>LQ>MQ!#311>OQ!}h2>SQ>TQ>UQ!{yS!{G5!zw/!z11!$XQD!$eE19TQ!,X$5S>`!%LmK9!s6&3x!,W5-S>a!%fh1>b!%M#?9Q8:O4S>cf9!s[/d!s5/!$ev,3y!tG+!s7&z!sP/!sC+;^!sg1S>eO4S>fO4S>g!'HGY:!$df+8GO8S>h!$d2Y:L!&EQ:;O6O7S>i!$aa`7Q3!,pI->j!tvZ!$ckF!,q#&Q9\O7S>k!t9C4J!$eSd!$z{~!$z{7!v>X5Q12Q55Q40O1S>lO2Q3`!#7m,!sc@>Z!&_&+1X!si&m!-/~+!$ea5S>n!$e_w!$eM&!#3hC4E!#;x$f9!#;^+oQ1PQ4pf:O2S>pQ1Q!$Aq$S>qQ1PQ1nf=O2S>r!#K;'f4O2Q1Sf4!#K9's!&Hb+!&HX%!sQ$>lQ4Sf:f;O2S>t!#=C$>tQ!vB$!$epb!$ejZ!$eX%S>u!$|C&28!#?h+7!#?:'!#<Y&!&6-$!#@p-jO1O2!s^&!,]tG!#=K-!$em$gp+01lp+01mp+01n!$ehRES>v!yJ$!$eh~!$eh~!$eh82O6O8Q=yf1O6Q4OQ=~Q>6!#i0&}!#Ot1!#T%$!-&=$!#QN&!#Q&%}O2Q=|f0O6S>wQ4OQ>1Q>5!#TD$f=f1g03?3S>xf1Q5Q!#_-%0O5O2i2n2Hr!ss$ni2o2r!#H#$oS>y!sm$3Q>4p+01A!#?}~!#?}~!#?}X!#?W,!#=-D!#<_D!#<$D!#;SD!#:b~!#:b~!#:bvS!#:RT\!#:B?z!#:B~!#:BD>oQ>pQ>qQ>rQ!#9Q:1RQ!#9H,!#9~$!#9H~!#9HF{Q!#7<~!#7<~!#7<?!&BR%O4i2p3A1!&E9$pi2q3A2!s3%qi2r3A!y9&r!sS's3Hms!s9$!s+%ji2t4__rc!s4$t!x|$si2u4Hinv!s4$uf1f0O2n211100001012!s/$0!#7-$ji2v3Hf!#7G$v!sSEw2H!,8y$w!sRC!s+$V!sL'0!sL-12l000i2x1!'V~$xi2y5Hacc!uK%yi2z4Hac!uK%zi2{4Hsok!s4${i2|3Hf!',X$|i2}3Hv!s3%}i2~5Hpin!sk%~i304Hsc0pB2130i313Hs!sx$31!$2C<!+F:G!s7&!+F;L!+C]-ei323H6!~M$32!-]y$2[0S>|Q61O1!+7T,!+>I%!+5k,]Q3=Q6^Q!+=\/>}Q!+6%+>~O3S?0Q!+991>~Q!+8W-!sY,f0Q>|Q6pO1!+8F/>}O4eQ!+86&Q!+816?0O3O4S?1eQ?1Q!+8+%!+7w&>}Q6xO3S?2!+7V2?2O4S?3eQ?3Q!+02'7FQ!++k5!++;F!&P{~!&P{b4i!&xPS!s%%!'zJ9!'yi33y!%z}2;O4S?4O4S?5!%=/7:`!'Jw%f<Q!'x%%8CO4!'w8[!'vSWAQ51O1!&66+?6O8S?!%77+!'kln!s+$!%5nGQ8_Q!'d=&!s+$!#7Q$!#7c$!%p>~!%p>~!%p>$!'d#4!'^q78hQ8jQ8kQ!']Z7!&/9~!&/9k8iQ!'U7X!'TH3!|O:!}/&x!&-M%!'TU&?8!'TU5!|dE!{[-!'LG~!'LG<!s+$`Q9HQ!'EX&!s+$!'EM~!'EM~!'EM1!s+$!'EB;!'8<7!'3?~!'3?~!'3?`!'2f9!'2&33y!'1p19XO4S?9!%Om:!s+%!#if%:Q8AO4S?:f:Q!'1Y59Z!|@S!'&u~!'&u/Q9dQ!&}^~!&}^~!&}^A!&f},!&bi%Q!&`T%!&^{&Q!&]+-:9Q!&\7$:<Q:=!&AA~!&AA~!&AAd!&Za9!&Z:-!{\&;Q:EO4S?;!|2::Df;Q!&Y25:GO4O4S?<!{xN!&Ow~!&Ow<Q:VQ!&I_~!&I_~!&I_~!&I_~!&I_~!{G%!%ai8!&Hr-!{G&<Q:bO4S?=!{G4?8!&H%1:c!#81Q!&@r~!&@rBQ:hQ!&;F~!&;F~!&;FA:kQ:lO6Q:neQ:peQ!&9A-Q!&8f+:zQ:}!%Q[$!&4{+;1Q!&4H-!&4=6!%|u~!%|u~!%|uf!%|G,!#7aO!%wj~!%wj<Q;[Q!%r}~!%r}~!%r}~!%r}~!%r}~!zA%!#7a8!%qu,!#7a&!%qz$S?>!#@&:`f<Q!%qc5;b!#7nQ!%i`~!%i`BQ;eQ!%dY~!%dY~!%dYA;gQ;hO6Q!%bY-;kO6Q!%b&%!%ao&!%C<2!%ae13=Q!%ae'S??O3S?@Q;tQ!%`#+?AdQ?AQ!%_z3!sN%!%_z,!%_'1!%^i+Q!%^d%rO1S?BQ<:!$l6&Q<<Q<>Q<?Q!%M8,<BO9S?CQ?!#9`'wQ!%LO3!sF$O4S?D!$OT$<EQ!%LJ1!tm%!%L-/?D!%L-$Q!%H:8!%Fb6!sl'!%Fb6Q<SQ<QQ<TQ?CO1S?E!%FX7Q<VQ<WQ?EO!%FD'?FQ!%F,3Q!%F$0?!$tv2!%Ei7Q<]!tJ&G!%+$'!%E_$Q<`!s@&H!%EZI<bQ!u80?FQ!%D-B!ts5!%Co7!tk-!%Co%!tc:!#qP;!%CX0sp!%CX-!%A2:<h!uF5!%?UA!uF5!%?;7!uF-!%?;%!uF4!tR'lQ?E!%=x,?FQ!%=UB!tR5!%=;7!tR-!%=;%!tR2!vj=q!vj4!%<y'!%:J4<wQ?E!%9/,?FQ!%8g?<z!u86!%727!u8-!%72%!u83!t@,!%6j><~!t@5!%558!t@-!%55%!t@0!vP<!%4s0!vP$!%4s'!%2R4?FQ!%2;?=7!t~6!%0^7!t~,!%0^&!t~1!%0^0=9!s~6!%/%7!s~-!%/%%!s~-!u|=;!u|4!%-g'!%+4<=?!td6!%&W4=A!td/!%%6%!td/!sf0!%$t2rO1S?Ip!%$t-?Jf!$#o$!%$oC=EQ?B!tI$!%#98!$~w/!t4%!$~w6?J!$~w/sQ?I!$~w&rO!$~w1s!$~w'?I!$~w=r!$~w,r!$m]$?I!$~w'?IQ!$~$$s!$~$3!$}f0!wq$!$}f&Q!$}a:!$}G0!sZ$!$}G'!$zTL!s^$!$zT'!$vU/Q=_Q=fQ=gQ=mQ=nQ=sQ!$mW$=xQ>8Q!$hO4>=Q>?Q!$g`7!$gL->BQ>^Q><Q!$WD~!$WD~!$WD]!$Vv9!$V:$!#I&'!sC2d!#IG/9Q>e!#bK$K!$U6d!#}c$!s6,!$Mr~2\Q>uQ!$HD~!$HD~!$HDU!$G_-!$F|~!$F|~!$F|s!ztE!zM/!$A}~\Q!$?U~!$?U~!$?UK!s6$!/we$q!s+$r!s>-!$?9%!s+$!$?1%!s+$u!$>$Gv!sLH!$>tc!tl$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB213!$>=$!$>0c5R!$>0]p!$>%'n10212m12U01021112x1112g!u#$m!s+$oi333H16!s[$3!$~?$|Q5z!$>Y+4Q1OftQ65fo!&;98r!%,N'fcO!%sO&q!s-&p!%,E'!sC$!%BcC?MO3S?N!$?u,!$?l'!,Vy-?O!$?l,?P!'Wl5rO2O2S?Q!tK$!,Ty9v!,V@Ie!u$$!w$%J!s-&WfbQ1^Q?QQ1RO2Q6hQ?Q!,V6?uQ!&>}-p!vj9s!vj,d!vj+r!vr1Q!,jo%!vjER!&>}8!,V'8?R!,V';tQ?M!,V'$!y'&?NQ!wH,!$C[$1!,U7&?M!,V0'?M!,V0+O3!$C{+!sv$?O!sv$q!sv%O2!$D%,!sF$!$D%+P!$D%$SeQ?SQ!,U/-uQ?R!&7U$63Q?OQ6wO3S?T!$D3,uQ?RQ?TO4S?UeQ?UQ!%3F-qQ6{O2S?VQ!,TU1tO2O2O1!%?=1q!,TR$?W!sU$c!y+$!z=$X!sM3DO2S?YQ1]fs!sH%Z!sH3GO2S?[Q1]fr!sH%\!,Ko$?]O2S?^O2fmQ4OQ?XQ?^fl!s1$ZQ?]fk!s1$\Q23fj!,TR7!uC%!yz%q!yz9t!yz,e!yz+s!z&1!{\&!yzF_!yz$!vK1!vA%6iQ?_Q!,TG4!v8$!sD'!,T?3!v4$!sD'!,T75?`eQ?`eQ7=Q?_fqQ7AO3S?aeQ?aQ!$IR$!%6C,fuO2S?bQ1SfuQ7JO2S?cO2S?d!sK/Q1cffO1O2S?e!$g^$ffO!'Ll%?fO2S?g!sz0tO2S?hQ1Sft!'cG$?iO2S?j!sK0sO2S?kQ1Sfs!'N8$?!s'$m!tG0!,k-$O2S?nQ!,Qu$!tG,oO2S?p!y+&qO2S?rO2S?!s~$tO2Q4!,QrGuO3S?u!#P]&ffQ?!s8$veS?wQ?v!$L]A!,Qr'yQ!'hs$!wH%x!,Qo/zQ!&LZ$O!%'Q4f{Q!&I#$O2S?yO2S?z!$[%0S?{!%4a1f|Q!&Gy$O2S?|!%/D3?}!%/D5?!+v=0!sN$~!%4[4f}O2S@0!/EP+~!%-=31@O!%1/2@1!%4_2A!td4@2!%4_8A!tf4@3!%4_5!/I<,t!w&&@4Q7k!%1y1!+|`$O2Q<!,P{0@5!'&D8w!vc$@6!+xy/x!%1j,7!'-~2@7!%3k1fz!%3h5@8!ud07s!uZ39!%3Y\A!tm-!'',+S@:!'%u;Q!x35R!w=,S@;!%3J7!$r}'F!zw0>!s_-<!$SXs!s+53{!$IP+!#v1-!$/,-?4O4S@=f1Q!,KR]!,JmY!$S@0@>O8S@?!$S@~!$S@H!$xE&1!%Se$S@@!s6&X!xs,WO2S@AO2S@B!$x[+J!#6]&@C!$x^/!,VD$@D!s5,!st$!sn$p!+~[$!,;>PGp+01Lp!'GI&!&_j%!,;>Y!vp$!$U|~!$U|~!$U|=?dQ?t!s/$bQ?cQ!#:05!#W83?xQ?{Q?}Q!#8/1@0Q@1Q@2Q!#6_1@4Q!#5u1@6Q@7Q@8Q!#4UR!#424!#3b-@<!%?@/!,:v0Y!,:v'Y!xw$O!+6k~!+6k~!+6k>!x,5!$[$@!#:F$?yO2S@E!#:B+?|!#?,17a!#=&4F!#:F/7c!#:B4G!#>f57cO2S@H!#:M2I!%LF8@O2S@J!'B5/A!#9b4B!tk5K!#>o2C!tm5L!#>o8CO2S@M!to3!%LS6EQ<rO2S@OQ8u!#>f2!#>7%!%L72GQ7p!t|5Q!#>{8!,iy$@R!#>{/z!#=4,8{!sp3S!#>{2|!#>{6!%L6&;I!u[1U!#>s\C!te-=S!#=X+V!#>s;S!x75!'@x-@W!#>s2>>O!%K-51V!tP&!-dB$@!,8v-@Y!$a^v@=f1Q!,6NF!#==,!$`z~!$`zEf0Q9e!#5_%!-n&$S@Z!,Qn+!wF'Z!#Fv$[!#=C+M!#=C'\!#=C/!,<'$@]!s5,p!+Kj&Z!,&BP\!,&B$Jp+0!#yu%p!+Y2&V!,&Ba!v}$!$ce~!$ce~!$ceO?gQ?s!s/$eQ?f!#=\~!#=\~!#=\?@C!#DG0G!#=W~!#=W~!#=WQ!x$~!x$~!+MD4!#I[,!x7~!x7~!x7P!}M&jQ?r!s/$hQ?i!}M~!}M~!}MCBp!#Nd&M!}H~!}H~!}H~!}H~!}HW!#A-J!+~bE!$r1$!+~H1f:Q!$rw%!+|?F!#AT-!$r6~!$r62f0Q@@Q;QQ@CQ!#Vl-Q@Ap!#Wu$!#@GHX!#Vd$Fp!#Vi6!+rSR!ub$!#5X~!#5X~!#5X>mQ?q!s/$kQ?l!#5X~!#5X~!#5X@@p!#]9&N!#?z~!#?z~!#?z~!#?z~!#?zTgQ9hf0Q97!w{~!w{~!w{K!}4&pQ!+pb$?nQ?o!#`k~!#`k~!#`kA!%\p%!#g}&!s5,p+01H!#JD~!#JD~!#JD~!#JD~!#JDa!x'+!x7~!x7~!x7R!+pb'O!+p_5Q!+pZ$r!$+o8u!$+o+f!$+o't!$+w0!$$[&!$+oC@^!+pW$@!/5I%@_!+pW9@^!+pW$@!/5O%@`!+pW9@^!+pW$@!/0=%@a!+pW9@^!+pW$@!/0C%@b!+pW9@^!+pW$@!-S_%@c!+pW9@^!+pW$@!&|'%@d!+pW9@eeQ@eeQ9uQ@^Q9{O2S@feQ@fQ9}Q9~Q6:!+m-$@geQ@gQ4OQ!+l~$yQ6jQ:7O4S@hQ!+kD7w!t-%i!s>$!+kD,6}!+k29Q!+k/'@iO!+9$&@i!sT2!$,69wO3S@jO!$,6&hQ@jO3S@keS@lQ@k!#3-A@EQ@FQ@GQ!#kJ1@JQ@KQ@LQ!#iq1@OQ!#h~1@RQ@SQ@TQ!#gfR!#gC4!#fs-@Y!%6ks!s+/:D!+jI5f2Q!%6u%:HO4S@m!#L3M!%6I~!%6I?f!-98,!+[s+Y!#fe%n!#fu';RO2S@o!#f[+L!#f['p!#f[/!,|,$@q!s5,!sg$!s|&!#M4H[!#|u'Ip!#|k&!#f]+U!+[fZ!vm$!#=c~!#=c~!#=c8!}[~!}[~!}[f!%9&<!}^0`!+[C&@r!}a3!%97$!+YNF!}^/!%8p~!%8pDf0Q9iQ@nQ@oQ@pQ!|t;T!|wp!+O/T!v-$!#BK~!#BK~!#BK;!#<C$!$OR%@iO1!+N~-6l!#<i'6k!#=?3eQ:oQ6jQ:6O2!+N`%Q:qQ!+NK$!#>Q$!+N;%!s1%!+N;1eQ@h!%;u&u!sY,wO4S@seQ@s!%<,&!+MW?!'iFAz!#DZ%;w!#Cf/f!+LR1!+LC6!+L9=@t!%=h/6}!%=h56}!+K#GxO3S@!$FI+iQ@uO3S@veS@wQ@vQ;7Q;9Q;:Q!+IPI?|O2S@!$FJ,7!1^6+!$,;/000S@!-k>07d!$%O4!-k:0!-qS/!sF${!$,}8AO2S@|!$,}/B!tV,M!tV3}!$,s2D!tX5~!tX1!,Ib00SA0!$,f5FQ@PO2SA1Q;D!s_'pO!$,W0HQ7rO!$,W2A2!$,W8!'0E$A3!$,W/{!$,W-|!sp34!$,W2}!$,W5A!1nx07!-BM2A6!$,_\D!$,_-!wA+SA7!$,_;!&ZE1p!-o7$!s`,!->k3@!1@B1Q80!sV/9Q!+FY~!+FY~!+FY-Q!}H%!#?~AxQ@yQ@zQ!|$2@|Q@}Q@~Q!zf2A1Q!z&2A3QA4QA5Q!xbS!x?5!wo/A9!%H_g!#IwO!%H_~!%H_?!#Iw'\!#Iw$@ZQ@[Q@\Q!$0n:!$0hI!#?@'!$0k9!+>UQ!v$$!#I2~!#I2~!#I29!|2~!|2~!|2e!%JS<!$;&%rf<Q;_!#Hu$!%JK$!+;xF!|\/!%Iw~!%IwD!$;8$!|Xf!+1B%!|[r!#Rg~!#Rg~!#Rg=!+1?$6}!#Hn'6}O1!+19=78!+/z6A:eQ!s&'!+/z$@tO2O6!'j/+7!%Kh%A;eQA;!%L`;??!'oL89l!'oL%!%LX&A<dQA<!%LX5?!%LX/wQ:0!%LX1f|!%LU,oO1SA=Q!'~v'!++;,!++-'!+'~'!+'v'!+'n'!+'f'!+'^'!+'V'!+'N'!+'F'79Q!+#F;A>!%M~DA?Q?T!#Iv&!%M~5!sF$O4SA!'o5%!%M~5!v|::0!'sJ&AA!%NB,A@!%NB?!'oV-:4f0O!#3$$k!%NX5!tF$AA!%NX::4Q<TQA?O1SAB!%NX>A!#j>$5RO3SAC!$o^%!'mv$z!'3B8<[!+vj'A?!'?$8fxQ;|f}Q5!/kd0!$pZ$:4Q<]!ti&D!%A+&:4f}Q<`!s=&E!%NtI;iQ!uT0!u72{!u7?~!sd$!u7;yQ5Af~!u79;iQ!u/,;if~Q!u#:!'l%Cz!'>5%@!t735p!s=,!/`P=|!$Sn+nO!$ks$A!0[_1!'>%$?yO!'Lq8n!/`B>|!'93AA!0Y4%AFQ?zO!#o%&!sA$?y!sA%?y!'=_5O!%Qi765f{!#UN&{!#r60AG!xV@}!xV>p+01AQAG!xY={!wK&A!x\9AG!x\-A!'HP$!x_5!u:&<QQAB!%RQ,!tw+<mQ<Y!tq>B!sa$!tq;|!tq&B!tq1!%Rp'Q!tq-!%XQ&!tq2!%V\I!#Tu$!z6'!%V\1<SQ:|QAB!%Rp,!uW,xQ<i!uW>EQ<h!uW5!%Va,!%R{'h!uC/!%Va%!uC3!tK3|Q<n!tK>FQ<l!tK6!%VZ+!%S-'l!tK/!%VZ%!tK0!%VXI!vf$!%VX:!u1/=5Q!'kC6!%VS0!u15!%VS+!%S9&<z!u1/!%VS%!u11!%V93!s~4!%V9,!%S9&<~!s~/!%V9%!s~-!%V7I!v/$!%V7:!td+L!'=o%G!'=o;!'^4&!#Zt$!s>,I!s1,!'h-&!'d?$!#~tC!u|6!%W7+!%TQ'7!u|-!%W7&!u|/!sf0!%Vw+!%TQ$oO1SAHp!'_D'O4SAI!%TQ8!sa2!%WZ$A=!tI+!%WZ%!'Ty'!tN7!sh&!vM%!#3@$O!#3@0>Q!t]%!s=%!%Tz0AI!%Tz/pQAH!%Tz&oO!%Tz1p!%Tz'AH!%Tz=o!%Tz,o!%Tz$AH!%Tz'AHQ!'Ts1!%Xr,!'TY%Q!tw+012mf1Q5p!%UO4!%ZB+?!z/&!%ZB+!%UO:B!zc4!0[QB!vV%93O2SAJO!'S^;N!#N#%!-yS$AKO!'S^;A!'S^A!0[`BA!1|%%AJ!#>M%AK!#:3+!sI&!1K_%AK!#<}=!%X,5!wN-!v<&Q!v<-!'S&-!'Rx-NQ90O2SAL!uj1!'RY-!+[Y&!-}l$AM!sP2!'RL,@!v<9!'R@'N!v<CL!uq&!-iS&AM!v<4M!sI&M!'R@4ANO2!%Zf'ANQ!'R8RLf@Q5PQ3>fxf8O?!'L^%!'Qw'=AQ=cQA>!'PT8N!vD-3O1SAOQ!'PM'AOO2O6!v+'bQAOO3!t+'!'P6&=E!t+'!'Np+!'En%!y:$1SAPQ!'Nd'AP!sx/iQAP!sx,!'N60N!#7E;!'SQ&!u-%B!#7H-P!s1,!'g0&!xP%BO!'N6HA>!'N65BO1O1SAQQ!'N/'AQ!u=/pQAQO3Q!%Aa'!'Mw-Q!$+\/!1RR%SARO1SAS!zN0!'Mj,P!sU/SATO1O3SAU!sS-!'M`,C!tl%VO3SAW!{%3!'MW'Q!'MW5AX!{+1R!za&!#kq&AT!z_'Y!sL-!#lq%AT!'%A&AZO2SA[O2SA\O2SA]O2!'MQ5Q!uJ-3SA^O!'MQ/=U!#Q>%!'M?&AR!xQ$!u;$!'M?%!sJ+!'M?&ASO2QA^f}!'M<'Q4OQAUQA]!'M92ATO2SA_!tC2X!tC+!%d31A_QAT!%d3+AT!t['2f0Q=W!tV0!'LV7RO3SA`O!'LV,CQA`O3SAaeSAbQAa!#wZG@XO2SAcQ1}Q8!2qg%SAd!#s=/99!#s94e!$~K599O!%<K2Af!#wI8!x>$gQ1}Q9!'Kh3!1t^3SAh!#wI2]!t`5i!t`0:X!tX3j!#wI5_Q9MO2SAkQ:i!uA0!y_%!%M<$!#wX0a!sH0S!sH%!t~3l!#wg7p+01T!|~%m!'K?2U!#u~,>!28H2An!#wm1p!'Le$!u{5o!u{0>Q!u{3p!#wp\]O!'Jy8^!uy%!ty'q!#x#;mO!#x#3!/@',SAr!%>U8o!t6&!'L1%Q!$~q32!'HQ&c!wS1SAs!$Ka/>[Q!'H~,f!'2Y$3O!#i;$!#oo~!#oo~!#oo8A_Q>_QATQ!~fGAcQAdQAeQ!}c2AgQAhQAiQ!|I2AkQ!{G2AmQAnQAoQ!yvS!yD5!xt/!x-1!#orD!'HPE>cf9Q!'H62!%pw1>fO4SAt!%pXd@>O8SAu!%pX~!%pX0!#yp&24!|q+!$M;$Q!$DS'!%R+&!}y0fO!'<&%4!'<&M!|O'!#pU$!s9$hp+01ip+01j!'<&TA!%rd~!%rd~!%rdNAWQA\!#P?&V!#>h/Z!#>h'!#?a%V!';v'!s`$XQA[Q!';s'Q!';n$P!';n-!se$n!s+$o!sY$YQAZf|!~c~!~c~!~cf!}zE!}S/!%s^~\Q>{QA!%s^~!%s^~!%s^~!%s^~!%s^~!%s^E!0Z;3!%sM+pQ!0W=<!0T_-!%s?$3!%s?J!#q`ClQ5Afq!#_'0!0ae&`O1O1!sC&!#qc=n!#qc+`!#Py&!0Xl:m!sL+SA!0Xl:`!#qq>n!#XdB!0Xl%A!0Xl&A!0Xl3A!0Xl%Ax!#qy?ei343K31!w7$4i352K!~I$35!yG+0!ym9i363K2!s3$36!yt7!sS173K!#3Q$37!sSE83K!#3x$38!sSE93K2!%y'$9!sSE:3K27!sS$:!sSE;3K19!sS$;!sSE<3K!/tU$3<!sSE=2K!t#%=!sRE>2K!s~%>!sR=i3?3HK'!}Q$?i3@2HB!s2$@i3A2ZS!s2$Ai3B4Hh63!s4$Bi3C4Hcbr!s4$Ci3D3Hop!s3$Di3E4RD!s4&Ei3F4!2u#&3Fi3G4Htab!s4$Gi3H3Hcb!tm$Hi3I5Hhold!s5$Ii3J5Hbits!s5$Ji3K3H!#9J$3Ki3L3H2!uM%Li3M3H!/xO$3Mi3N3H!/xM$3Ni3O5Hdidx!s5$Oi3P2HM!s2$Pi3Q2HK!s2$Qi3R4reg!t7%Ri3S4!tE+Si3T4!tb+Ti3U4!sv+Ui3V2o!u3%Vi3W1m!s1$Wi3X2SV!s2$Xo").
Qed.

(** DL2: +0x4d0 .. +0x4b4, the second-level distance code (L2's twin on the distance table) *)
Lemma blk_DL2a : forall SV m ob didx hold bits regs,
  KC regs -> MEMIa SV m ob -> 0 <= didx < DCN ->
  getr regs 11 = zw (DC + 4 * didx) -> getr regs 13 = zw (code_op (code_at s (is_distcode s) didx)) ->
  getr regs 22 = zw hold -> getr regs 23 = zw bits ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ bits -> code_op (code_at s (is_distcode s) didx) < 16 ->
  code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx) < DCN ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_fast + 0x4d0)) : word) m s6a_rom)
                            (mkst R ((waddr! (AddrA.f_inflate_fast + 0x4b4)) : word) m s6a_rom)
   /\ KC R
   /\ getr R 11 = zw (DC + 4 * (code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx)))
   /\ getr R 10 = zw (code_bits (code_at s (is_distcode s) (code_val (code_at s (is_distcode s) didx) + hold mod 2 ^ code_op (code_at s (is_distcode s) didx))))
   /\ (forall r, reg_in r [6; 10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Iff3 ()) [] "#7#,p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O1S1>g0048S1?Q14Q15Q19!s\%@O1pB1000g004ZQ12!s%%g019UQ!tH$GmS1A!t?$!t7&BO1S1CQ1>O2S1Dg01:AS1Ep,2spp,2ZPp,1Sp,2I0p,2P0g01;Pp,1sp,1cp,1rO3S1Fg00ZGS1Gp,1sO1g01<YS1Hg00NJS1Ig00O^S1Jp,1Sg01=f!sM%O4S1KQ1HQ1IQ!sC+?AS1L!sF,Mf0O:S1Ng005hg007?S1Op,3mem!tp$g008SS1P!uZ$09ep,1cO1O2S1Q!u3/P0f7f6f5O:g00;?S1Rg00DgS1Sg00ECS1Tf5O2S1Ug00EaS1Vf5g01E5Q!tZ+1S1WO2O2g00DMS1XQ1>g01B4S1Yf3g01C5S1ZQ1Cg00A_S1[Q1AQ!vy%\O1S1]g01CXS1^g01D4S1_Q1CQ1]O2dO3S1`!s~$JTS1ag00GPS1bQ1Mg01PdS1cQ1[Q!x}%df6O!yh$O3Q!tQ$Q1Yf4Q!tG$Q!tB&6!s+$!xJ&eO1S1fO1S1gQ1^Q!tE&g!tE$O2Q1ag03AJS1hg01I1S1ip,1s!uk+f7O3S1jO1!t?15!t?-6Q!uV%kO1S1l!t2-l!t2,f7!sf16!u#1!sf$mO1S1n!sf-n!sf5RQ1SQ1Tf8O2S1oQ1Vf8!sj$!{|$pO2O2!sJ,:O2S1qQ1Vf:g00WYS1r!t~'!v9&sf9O2S1t!s^%VQ1hQ!uu3<O3O1!s]$!}9$u!sO&bg03ShS1v!sW4=O3S1w!~O$YgS1xf<Q1rQ1s!t'$wO1!x'$2Q1WO2g01F@!{/-p,2ra!|f/!}26p,2WBp,3RNGp,1Cf@g01G[Q!{w0!se%!{`0Af@f?f9O;O?g00@\Q1Of@Q1MQ1dg00B=S1yQ!s%'g00B\S1z!vB%{O1S1|O1S1}Q1W!ue3O2S1~O7!u|4?O3Q12Q1hf0O1!s0$bQ1vf1O1Q1xf@!v1%f0!v''2g00]:S20!sQ,2!sQ%A!sQ&!vV&S21O2!y]$2f0Q21O3g03Bbf!wk$!xg&Q1hf3O1!xA'f!x/'!#6a$<O1S22O1S23O1S24!~/%3UAf4!sj0vf4!sj+!s2$!sj-!s%423!|/$1S25!s/%!s3%6O1S27!t0%2[IS28fD!uF&4O2S29g00UUS2:!s8$Q!uu/5!uu%DQ29O2S2;O2S2<!uq+3Q2<O3S2=eS2>Q2=!sa'hf6O!v?,5!s7'3S2?eS2@Q2?!sP'!wv2GO3S2A!s`+7Q2AO3S2BeS2CQ2BQ!tq%7O2S2D!v1$TQ1sO2S2EQ!}=$!s7$tO2!#9o$!s+%S2F!vk'!sQ$Gg00X6S2Hg00XRS2IQ1sf:f1O3pB0000i202HapB0120S2JQ2GQ2H!sh'!vS$:O2S2K!t4-!sP$L!tl%g00V=S2M!zW+2NQ2E!sf&!s=,!t{'!}J$!sT/O!s~'S2P!s/'Q!tS&!tz$!sT+!u%,!t{'R!t{0!sq,!tq'Sg00Y6S2Tp,1S!y_$9O1S2UO2S2V!s\%p,1SO2!sh'!s@$W!us'x!s]$2UO2!w$3X!ur%!#6F&!s%/!#5:$2YO1S2ZO1S2[O1S2\O1S2]O2S2^!v<-]!v63!sH$_!v0,`!s/'a!v01]!v&5b!v&1_!v&3c!u%-;O1S2dO2S2e!t\-d!t\3!sH$f!t\,g!s/'h!t\1d!t\5i!t\1f!t\3j!{A&OO2S2k!tS+fP!tR1fQO2S2l!wE3m!tN/fR!tM5n!{+6RO2S2o!tW3p!v5'G!zQ,q!v3,!s=,!v90!sT/r!v?,s!s/'t!v?0!sT'!tv5u!vE1r!tl3v!|r+[bS2w!tC,x!w~-w!|r9!sT-y!tq,z!s/'{!x21w!tq;|!tq1y!tq3}!v_'pO2S2~!vY-p!vS3pO2S30!tZ+3!#GV%S32!vM1p!tT433!tT030O2S34!tW035!{G,!}&$36O2S37!t_,36!t_2!sH%8!t_,9!s/':!t_036!t_5;!t_18!v523<Q2TfZ!z9&JO2O2S3=!{K&ZO2S3>!z[0KO2S3?!#47'1xf\!s@&LO2S3@!#4133AQ2Tp,2ZP!#4d$3B!sa%!s9$O2Q!#4t/!sL'!sj3Cf3Q20g00]TS3Dg00^:S3E!s\$sO2O2Q2EeS3FO1S3GQ39f6Q!s3%HQ31f9!s3&IQ2zf<!s3&JQ2sf?!s3&K!uf&_O2S3L!~60`!t[,S3MfB!sX&NQ2gfE!s3&OQ2`fI!s3&PQ2PfL!s3&Q!t#&T!#341!v#$R!t#,Sg00U5S3Tg00^[S3UO1Q10Q3UO1g010oS3VQ1!#P4$_eS3W!s3'c1S3Xg00`gS3Y!s;'aRS3Zg00b1S3[Q3[g00bQS3\g00cUS3]!#B,$d@S3^Q12Q1TO2S3_g011MS3`Q!s<&sO2S3aO4g00emS3bO7g00foQ!t6&Q3\O2S3cg00gQf0f2!wf%hCS3dg00hcS3eO2S3fQ1XQ!s9$iCf0f2O2Q3eO!s7%o!tM%f1O3O4S3gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q2Ef0i247__arith!s<$4S3hi257__sat85!s:$5i26!s7&3!s7$6i27!s7&0!s7$7i28!s7%78!s7$8i29!s7&6!s7$9i2:!s7&4!s7$:i2;!s7&2!s7$;i2<!s7&!s{%<i2=!s7%6!s{%=i2>!s7&!tg%>i2?!s7&!t4%?i2@!s7&7!s7$@!s_'A!s=&9!s7$A!t/'B!t@&1!s7$B!tW'C!s=&!ue%C!u#'D!s=&!tL%D!uO'E!s=&!tA%E!s+$8i2F!s=&!tA%F!s+$7i2G!vX&!tA%Gi2H!s7&!u}%H!s+$6i2I!s=&!vM%I!s+$5i2J8heq_here!s8$Ji2K6heq_o!xS%Ki2L9heq_didx'!s9$LQ!#FB%!#Ev$!#EF$DQ2FQ2JQ2LQ2NQ2QQ2RQ2SQ2VQ2XQ2^Q2aQ2bQ2cQ2eQ2hQ2iQ2jQ2kQ2mQ2nQ2pQ2qQ2tQ2uQ2vQ2xQ2{Q2|Q2}Q2~Q32Q33Q35Q37Q3:Q3;Q3<Q3=Q3AQ3BQ3CQ3GQ39Q3HQ31Q3IQ2zQ3JQ2sQ3KQ3MQ!~{$Q!~t$Q!~m$Q3QQ3Sp-0!s%%!#Yh'!s%8g00HRS3iQ3Ug00mgS3jg00nSS3k!#ZC$QmS3l!s1%RVS3m!s1%S7S3n!#C[$2S3og00o<S3p!sz$y!s%1}O1S3qO1S3rO1S3sO1S3tO1S3uO2S3vO3S3wQ!t<$Q!sg%3tO2S3x!s4&1zO2S3yO3O3g00oeS3!s7${Q!u&$Q3{Q3TQ3UO1O3O3S3|!#4w-QS3}!sx$!s+;!#5=$f:g00_GS3~Q12f:O2S40O4f:!sL'!s=$8O2S41f:!s['O4S42O4f3!s7,!sX,!s^-4O2S43!s^1!t&35O2S45!sJ16O4O4f1!t~9!s6;!st$9O2S47!st/!sq$!sk<!sa-7O2S48f6!tW/9!sp3S4:O4Q!#8d+`CS4;!#7O+ZQ3[!s%$\Q!s=:3X!s=9]!tW$_g00dcS4<Q3aO4Q3bO7S4=g00fMS4>Q3[O1!t#:g03VO!s?7O5S4?Q!sc'!tMBQ4<g00eJS4@Q12!#S^,eO1S4AO1S4B!{]$4C!tm&O8O8Q!tiA!v%ZQ4<Q!tU&!wa$D!v/+E!uEL3`Q!tx-!tvC!st@4Dg01SUS4F!td'AQ1k!v'%G!ti+H!t2Bg017XS4I!v/\!t9,Jg01T<S4K!s[7f<O6S4LO7S4M!weDI!web!y<+BO1S4NO1S4O!v7%P!t|+QQ!tw:=O6S4RO7S4S!tw~!tw%!#T?'8O1S4TO1S4UO1O2!tt+V!tt;>O6S4WO7S4X!y\`!t]0m!tH-Y!s}mk!s}-Z!s}m6Q4T!vK0[!t&c3`!t&'8O2S4\!t$+]!t$m!#Yt%2S4^!t,+_!t,,EO8!s$3S4`O8O8Q3cQ3gpB212!#B]$!#BR$3i2M4__x1pB012Mi2N4__x2!s4$Ni2O4__x3!s4$Oi2P4__x4!s4$Pi2Q4__x5!s4$Qi2R4__x6!s4$Ri2S4__x7!s4$Si2T4__x8!s4$Ti2U4__x9!s4$Ui2V5__x1!#Q&$Vi2W4__p!t[%Wi2X4__p!t[%Xi2Y4__p!t[%Y!#AII!#Qx-f;O2S4a!#P,/4b!sB&!vq$c!#N$$!sO%d!sI'e!#c@%2f:O3S4fQ1RQ4af=O2S4g!s3&?O2!s0&AO2Q4a!s%'d!s%$!tB0!s+\12M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$YS4hf0Q1Vfe!#Wi&ff!#Pn%eO2S4i!#Q'%hfWO1Q24O2!sD&VO2S4j!s?&fffe!#c@'!#[H'!#Y^'!#m9%ZPfVfMf1fPfSf[f\p,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP0O!#J4$!#J%$!#KD$!#L_$!#K9$!#M5$!#K-$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s>-A!sP-B!sb-C!st-D!t--!#LM%!s+$!#LB%!s+$G!s+$!#L+%!s+$!#Ky%!s+$J!s+$K!s+$LO4!#sq,Q2;!w-%2;Q29!#l:$1ZeS4kQ1sf5Q1[Q2ZO1S4l!#l-/6!#l-$E!wY&5O2S4mO2O2S4nO!#k,&4Q4nO3S4oeS4pQ4o!#l5+7O!#l5+6!s7'3S4qeS4rQ4q!#l59HO3S4s!s`+8Q4sO3S4teS4uQ4t!#cr%8O2S4v!#cr+9O2S4w!#Wg%!#j~/!|i$x!#ck/;!#\q34y!#ck5;!#['/!sM$z!#O0N!tw$PO2S4{!tw,Q!#Y]'!#dn/!tt$|!tt0S!tt5}!tt6S!tt5~!#PHS2Tf[Q3?O2S50!tw&[!#_#'3@!#_2-]!tF&MO2S51!#^F352!#Q7D!t/%`O2S53!#\b/a!#]`,54!#Q\8!sc%U!ve+4j!sY,5Q3h!{x-!}v~!}v~!}v$Q!|[%!|7%!{_%4vQ4xQ4yQ!zDP4{Q4|Q4}Q!y+V50Q!x=G!wp;55Q12!#Sp&!#Si&!#PC%1O2S56!#Ow&!#JwYQ!#aA+u!#B>+57!#LUH4DQ4<!sf&4l!sf+!#@P<!#@H$!t=$Vf0!tB$Q1Sf1!sd$!#<+-f0fWf[O!s]%!#9G~!#9G~!#9G25Q1SQ4m!#l]%!vO$2!z^~!z^~!z^,!#Cc'!#CfD!s%%!#\-%j!#\j/!#]P-3uO1S58O1S59O1S5:O1S5;O2S5<!sZ'vQ3yO3S5=O3Q3zO2S5>!s~&5>!#]--!|@,!#\xA<!s6&41f7!#Yl-f3!sO:!}9%!td$?f<!sY/S5@!#[<$!#]5'1!tGG7!sl1f4!tG@<O2S5A!sY/S5BO4S5CO4!sQ,!t$%5!t3,0!sX1D!sS/!s~$6O2S5E!tY1O4!#\e+!#Y]{AQ!#Tf%5F!#43'G!#TCCJ!#\KM!#V0,!#NT$5H!t8+I!#\9]4=!s_D!#^B+4J!#]K~!#]K'A!vo$NO1S5J!ub%K!ub+L!vRL3`!#[:+!#]Xa5KQ!#]S+6Q1kO1S5MO2S5N!t/&!#YwY4EQ4W!sd\!vpF!to+S5O!#Z@:?O6S5P!tT\5G!t#;@O6S5QO7S5R!v>[!#^;;AO6S5SO7S5T!#XAb!z7+4B!#?&,U!u%D!#\gl4U!tG-V!s}c!#Za+!uF/W!uFD]!#4=Mg00jNS5X!u4$DQ5HO3!|y+!s$;!#B4@!#[N$!#[F$!#[>$!#[6$!#[-$!#Z~$!#Zv$!#Zn$!#Ze&Z5__x1!#Zf$Zi2[!s5$!#Zg$[!s+$W!s+$X!s+$Yi2\4__p!#\H$\!#><S1o!#KD%<O2S5Y!s3&3O2S5Z!#Ls-!#[S/>O2S5[!sE04a!#[F%!sB$\!s<&!#RN$<f=!$I[-4O2S5]f@O!$IK,?O2S5^fB!s:%5[fDO2S5_!s3&FO2Q5[!s%'\Q5\!#Nz&bf=f>!#No2!s+h!#[x`Z!s+$[!s+$!#\+/!s+$\!#\/$f!#\/'g!#P;%fO2S5`!#\/'X!#\/'VQ1v!s5%7!#\>'WO2S5a!sN&fWfgff!#\@FQ1xfgQ5aO2!sz&f;!#\Q'Tf\f]!#\SRM!{[$!#J2~!#J2~!#J2'Q1Ug03W3Q1OfJQ1MQ1WQ1~fHQ1b!s%$MQ1cQ1dfHO2O!$0w$f9fB!#\L/8!#\L$G!wg&7O!$LK$5b!#[{,5bO3S5ceQ5c!#\F+9!#\F,8!s7'3S5deQ5d!#\C9JO3S5e!s]+:Q5eO3S5feQ5f!#ZG%:O2Q2E!}R+!te&<!|>3!#ZA/=!#ZA2!#Z>5=!#Z>2!#\1SR!th%!~[%SO!$6e0T!to@U!to@!$7E+!th'!#[}T]Q51!#[e&f]!#[o+!tk$N!xm%!#\%&_!s=&OO2S5g!u/4!#[~Ib!ux2c!so,!#[x>W!s]2XO2S5h!s`+!#80$!#WS3!#J},2O2f1!#KH-i!#Jw'!#Dm@X!s+,4Dg01T`S5j!s~$!#Wb$dO2S5k!#<4$3S5lQ3aO3S5mQ4FQ5m!#E9&!#<,ES5n!#:H&X!|w'bf0!}B&1!}B+S5oQ5oO3!xd$!#7`%S5pf0fjQ1M!#W^~!#W^~!#W^9:g01UCS5qQ10Q1@O1S5rQ5rQ1R!vD$?Q5rO1S5sg01U]S5tQ1OfKQ1a!#4y2I!#4M$u!$Bm$1Q1{O4g01V]Q5rf0O2S5v!$`l%2g01W?S5w!$[?$!$^^4IO3S5xO1O3O2i2]2bs!x-$]O2g01YVQ1j!$Y},g01X<S5y!s<$S5z!{,%5zQ!$ZV$Q!#l3$HQ2]!#6]/:!#6]$IQ!$`i$S5{!#63,5{O3S5|eS5}Q5|!#6Y+;!#6Y,:!s7'3S5~eS60Q5~!#6\9LO3S6!s`,<Q61O3S62eS63Q62!#4u%<O2S64!#4x+=O2S65!}J0!#@+3S66!#4~/?!#j2367!#6r5?O2S6!$I}269!#6xSTO2S6:Q2EQ55!t_';!t_0W!t_5<!t_05a!tU3=!#6eV_Q5gO2S6>Q3L!ua0PO2S6!$Ks/aQ2l!vf5@!#6]J!$Vx+4i!#jx'6A!#6Y>Y!#6Y1Z!tM,S6B!#kZ~!#kZ~!#kZ4!|<%!{p%!{@%64Q66Q67Q!ysP6:Q6;Q6<Q!xzV6>Q!x:G!ww;6B!#L[%!#;02!#kSD!#TS:!#TP83O6S6C!#l0Mp!#Qd+6DO7S6!$9dI!#l5-2]!#l5K!#P'%!#O`%Rf1!#lC%pO2O2S6F!#lH$2]!}t0!#;r$Wf!#uz&jO2fjfaO!$KJ$!#lX~!#lX~!#lX7!~$%HO2Q2_O2g03X@fJf:!#9Z/;!#9Z$JQ2KO2S6GO2S6H!#8U'9Q6HO3S6IeS6JQ6I!#9]+<!#9],;!s7'3S6KeS6LQ6K!#9]9MO3S6M!s`+=Q6!s8$NeS6OQ6N!#7Z%=O2S6PQ2EQ5[!#4D%!#8Y/000S6!$iK/f@!#7k4R!#9L5@!#I@2S6S!#9ISUO2S6T!#;L+V!#6:'!#8x/!tt$U!tt0X!tt5V!#9a0h!tm3W!#9aV`Q6?O2S6XQ53!t$&2l!#9W-bQ2o!#9W4Y!#9WJe!uh,`!#8u+Z!$Pb9>!#9P/[!#9P-[!#Z\J!#ql2l!s+$o!#qu%58O2S6\O3S6]Q!#qL+6^!s^&6^!#qLW:Q!$Ni;!$NJ,!$N@$!#oG&!$NK-6_!$MZ%1Q4:O4S6`!#o-Y!#lRO!#nIOmO1O2S6!$MH'6bO8O8S6c!#m:Y!$K#P!tF-dO8S6e!tDD!$JCBQ!$I&D5!#jFD!$GuDX!#h'd!$E7D!$DUD!$CuD!$C8-!#o%;!#=yK2d!#=4+7!#gM~!#gM2!#>&%B!#g/+!#3@J4bQ4eQ4fQ4gQ1Vf4!$'{%RQ5Yf@O2S6f!s3&BO2Q5Y!s%&!#f[$<O2S6gQ6g!sI%Q1Vf<!uz%!#68/!s+b!$BKm!#e?$k!$rz$6hQ1Vfl!#6v%kO2S6!$BK+]!$BK0\O2S6j!s?&flfk!$BKG\!#dx%Yf`fafb!#dxR!#@N$!#BR~!#BR~!#BR1Q!#AX$!#A4$!#@\$6PQ6QQ6RQ!#?KO6TQ6UQ6VQ!#>:U6XQ!#=\F!#=A:6[!|^B!#<u2v!$eX0sO2S6k!$/C$6l!#<u%!#<i+!#<gK9!#<>&!s1$!$/50!#<y'9!sa043!sQ/!sh,5!s1,7!ss1!$dW0!tH&!tX<9!sc5S6m!#=fB!#<6D!#6y@P!#M/+!%6v=!s%~!s%=26!%82+!s$sS6n!s,%oO1S6!#Pe-q!#;6C!#;'^!$_[+6r!$+A\!$^H;;O6S6s!t#F!#>z~!#>z~!#>z8g0124S6t!|f$aQ1=O3S6u!w0+v!#?06!#?&uW!#52A!#NF%q!#M&0wQ1Sf8Q6pO2S6x!#}X+2O2S6yQ1Vf!$pH$6z!#?<$4wf<O2Q4w!s%&!#?/$!sH${Q6{!sI%Q1Vf9!%0E$6|!#?2]!#>xZWf0Q6hQ6jQ6i!#>%IlfMfR!#={V!#<a$!$YJ~!$YJ~!$YJ3!#m5'DWS6}fJg01_CS6~g01_aS70g01`hS71Q!${-%f:O3!s2'O2O2Q6GO3fHQ!%VV<Q1F!wO,1KQ1MfIO:!#oS&>Q1YfJ!%PF&sQ1^O3S72O2Q1a!sx$!%P0'!sS4[Q4TO1S73!s[&4!s[$g01[LS75!s^@AO1!s[&6!t8'ZP!sX@U!sX+7!sX&1S!sW?1AQ1fO1!s\+8!s\$Q1b!v7$g01\XQ1F!vb$1S79!so>6!so$S7:!sr+;!sr-P0g01]n!sr-<!tc@4AO1S7=!sr+>!sr&KO1S7?!uw>BO1S7@!s\&A!s\&MO1S7B!s\>O!t7+C!sY%6~Q70Q!yf,!%@z+!ym/1S7D!u=>!tZ$E!t#&F!t#%!sc'1S7GO3!s^536!sV&H!u2&sO1S7IO3O2!s$3Q5qQ1D!s%$Rg01aTS7J!%T:$RNGg01b\S7Kp,2fxfL!t+$=!#@\,A!s%7!#?Q05M!#>a57L!s51M!t}&NfQg01c]S7OO5Q!tF'0!tF4!s%'!sn3P!sn&QfQQ7OO5O4!vu$N!v{00!v{']!sT&RO2S7S!#yj&!#yg&=O2S7T!%]=&!sf7[!$Fe$7U!sn&VO2S7WQ1aQ5y!%Xw$!sa$4Q1CO1S7XQ!%9^%1e0S7Yf0Q3iQ7X!xY-e!yW&!s?&7V!s/'R!sQ1g!t?&ZQ3TQ7X!#^X$O3O3S7[O2g01f7S7\O3S7]!u,,!$ZS$7^Q1YfNf1O2O3!#:&$i2^1rpB112^!y''i2_1!#<y$_O2fI!sk,LQ!#4]?MQ!#4G%Q!#4B5MQ!#4/?MQ!#3t>MQ78O2Q!#3C3MQ7;O2Q!~g4MQ!~L$!~D4MQ!~-$!}~4MQ!}k$!}@4MQ!}&$!|u1MQ!|g$!|_:!se/N!v/?N!v/AN!v/@N!v/:N!v/:N!v/:N!v/:N!v/:N!v/7N!v/=!#3f-Q!#3a,!~<+PQ7NfUQ!~P27Q!s:&!}y5!}a5AO2S7_!}a3!}A,!#o/1AO!%^&$3!|j$!|1'!|$%R!|$/!{{1!{v+0!uo,P!xN?Q!xNAQ!xN@Q!xN:Q!xN:Q!xN:Q!xN:Q!xN:Q!xN7Q!xN>!sc/R!uhAR!uh@R!uh:R!uh:R!uh:R!uh:R!uh:R!uh7R!uh;!{6DTQ7NfY!{66Y!{6LE!t9$!{3IE!{3>V!{3QT!x+AU!x+@U!x+:U!x+:U!x+:U!x+:U!x+:U!x+7U!x+<!sa/V!uG@V!uG:V!uG:V!uG:V!uG:V!uG:V!uG7V!uG9!zKDXQ7Nf]!zK6]!zK@5u!z<:5x!z'<Z!z'QX!wC@Y!wC:Y!wC:Y!wC:Y!wC:Y!wC:Y!wC7Y!wC:!s_/Z!u#:Z!u#:Z!u#:Z!u#:Z!u#:Z!u#7Z!u#7!yBD\Q7Nfa!yB6a!#4gKM!t9$!yQ96M!yQ<^!yQQ\!w2:]!w2:]!w2:]!w2:]!w2:]!w27]!w28!s]/^!te:^!te:^!te:^!te:^!te7^!te5!xoD`Q7Nfe!xo6e!xoLQ!xo>!#:X2Q!#:X=b!y$Q`!w%:a!w%:a!w%:a!w%:a!w%7a!w%6!s[/b!tK:b!tK:b!tK:b!tK7b!tK3!xLDdQ7Nfi!xL6i!xLLU!xLNU!xL>f!xLQd!vg:e!vg:e!vg:e!vg7e!vg4!sY/f!t1:f!t1:f!t17f!t11!wpDhQ7Nfm!wp6m!wpLY!wpNY!wp>j!wpQh!vM:i!vM:i!vM7i!vM2!sW/j!so:j!so7j!so/!w<DlQ7Nfq!w<6q!w<L]!w<N]!w<>n!w<Ql!v3:m!v37m!v30!sU/n!sU7n!sU,!v`DpQ7Nfu!v`6u!v`La!v`Na!v`>r!v`Qp!uq7q!uq,g01fW!&9X2!&:78Q!&Bd%1gk!&Bd'7`Q1Q!s?+iD!#g'%2S7a!&C|$fxfwfvp,1AfpOB!#e`$j^S7bQ1Ofw!$o1%!#d+02Y!#c}+cO1S7d!v~%!sZ+1S!sY1!#ep&7cO!#db,O1S7e!w`&VQ1TQ7`O2S7fg01kkS7gQ1Ofx!uY$Q7`O!%~e%!sT,1QO2S7hQ!sO,P0Q1Q!sO57aO2S7i!sO-WBQ7a!sO/!u0&!v0$[Q25O1S7jO4!s>,J!s>$2O1S7kO4!x>'!#3&&!sM%!%}8%!v+1!&3C$!u^'7f!tT&y!uN7!uC+y!uC7!u8+y!u8=xQ1IQ!u0-xQ1JQ!u$1!|YDuQ7Nfz!|Y6z!|YLf!|YNf!|Y>w!|YH!ua%z!wD7{!wD9|!wD@|!wD@|!wD={!wD2{!wD6!sS+|!ti9}!ti@}!ti@}!ti=|!ti2|!ti3!y,DyQ7Nf~!y,6~!y,Lj!y,Nj!y,>{!y,N~!w,8p+01A!w0?!sG'!w3<!sG'!w69p+01@!w91!s9&!w<2!tb2B!tbCB!tbCB!tb@A!tb5A!tb1!xvD}Q7Np+01C!xy5!s=,!x|Gn!x|Nn!x|=!vv$!y#I!w/-D!w/CE!w/CE!w/@D!w/5D!w/2!t?2F!t?CF!t?@E!t?5E!t?/!xFC!yR$!xI&G!xI9G!xILr!xINr!xIAD!xII!vg-H!vgCI!vg@H!vg5H!vg0!st2J!st@I!st5I!st,!w[GF!w[&K!w[9K!w[Lv!w[Nv!w[AH!w[I!vD-L!vD@L!vD5L!vD-!sQ/M!sQ5M!sQ'!vmGJ!vm&O!vm9O!vmLz!vmNz!vmAL!#:nL!tr%!uy4P!uy'g01m7S7lg01mXS7mg01n`S7n!sN&Qg01ofS7o!tE$g020jS7!$MZ$iQ12Q1M!s/%!t5%!s1$f}!s9,N!s1,!sO&f|!s`'vf~O1!s3&!uy6|O3O1Q3TQ1!vS$!s$1g021GS7q!s0$2NS7rg023QS7sO4S7tO3S7ug024US7vg026eS7wg027mS7xQ7xg025]S7y!&723!s%L5;O1S7zO1S7{O1S7|O1S7}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85O1S86O1S87O1S88O1S89O1S8:O1S8;O1S8<O1S8=O1S8>g03L0g02;ES8?Q1dO1Q!u'%!sF%@!$=@$S8AQ8?Q!#Ne$!$:A&!$60$8BO2S8CQ!$NRSA!s%?2\!#NT0!s$ES8D!s,%E!v^$zO1!u$$TO1O4S8FQ3iQ7mg02<MS8GQ7\g02=U!sI'!sQ/H!sQ%Q7vQ8AQ1sQ1{Q!x658@O1S8IO1S8JO1S8K!tK%LO1S8MO4S8N!sm,7wg03YXS8OQ1pQ!y5$Q7xQ8>g0295S8Pg02:=Q7yQ!sr%Qg03Z`g03[hQ7!tj$!$:?+8R!sN$!tG$SO3Q8R!#8O$!&M'$8PQ8M!s3&S8T!uM$[!sa&O2S8UO2Q!ww%VQ!vG9W!u,&!u}/7wQ!u1%8T!sf+X!sf:Y!v\-T!tK'!sO+!yq&!vD$ZO1S8[O4S8\!tB'GQ3eg03]0!w^7]Q3TQ7mO1O3S8^O3S8_O3S8`O3S8aO3S8bO3S8cO3S8dg02FKS8e!#3i&!&sS+!~\+!#4d%sQ1!%5//!s=$!vq+fAf1f0p,6Hrng_S!s/'L!s/'Dg02Ga!#7x%!#5[$1Jg00Q2g00RHg00S^!&l=X1COCS8fp+01I!$zD/~O1Q1x!#5P$!$c6$}!x\%gO2S8hO!$yF&|Q8hO3S8ieS8jQ8i!$zN'p+01@!$zQ,~!s:-3S8keS8lQ8k!$zT8!vl$O3S8m!sf'p+01AQ8mO3S8neS8oQ8n!$xk$!s@$O2S8p!$xn'p+01BO!%0,/p+01CO2S8q!$Oc0S8r!$x~-p!#BV%!$y%08s!$zw4!sP$O2S8!&hK-!sS$u!$z}Rp+01YO2S8v!u80Z!u85[O2S8w!u83x!u83\!u85y!u89\O2S8zO2S8{!u;1|!${KUp+01d!t&,T!yG%}!uH,dO2S8~!tR3U!{n%!${o%p+01f!sC,VO2S90O!$lm1S91!$|#Ip+01iO2S9!vj4j!s{,S93!%6h=p+01^!wR5_O2S94!si,5!%FF4!$cC$!$c8+!$Zp9=!$w_AaQ3`Q5k!$rd'!$ZH:Q1RQ2G!tv$sQ1dO2O2f!&V0$!$l_~!$l_~!$l_2!#3i$!#3?$!~a%8pQ8rQ8sQ!},P8vQ8xQ8yQ!{NV8}Q!z<G!yi;95Q5nQ5pf0p+021!%Iq~!%Iq~!%Iq<CQ5qQ!%Id-5sQ5t!#;i%R!#Jj$g02EGS96Q!#H]$MQ!#HX:P!#H:%~Q!#Hk2p!#Hc+!#Hv&Q1vp!#9X$!#H[<}!#H[>Q7qO3Q7rQ7sO4S97Q8CO2Q8EO2!#?C+O4Q!%K:+Q!%K5%96Q97!#?+'2O3S98!#L0%]O2eQ!#KL+Q7tQ8FO4eQ7lQ7mQ7uQ8HQ8!%Y`'T!#;7&Q96!sR$!sz'S99Q99O3eS9:!sv3HO4eS9;!sy-NQ8bfu!wPF!u1'A!#Cd&!%Mz$!uZ=MO2O3!uR>N!uR1WQ8ag014=S9<Q12Q8g!sy$!tf=S!y8+YAS9=Q1x!#Aq&!#At%f1!#7&$!%S[$9>!#94$c!xk&AO1Q!s:%S9!#El+2S9@Q30O!$|j%!#E3$9A!xKI1TO3S9B!uj,i2`1z!s3$`Q!uL%!tp1Q8gQ!tf/f~!tc-C!tc/D!v'IQ9=f1Q!t~>!tl/!tg%S9EQ!#Eo?f|!#G]'9D!#EWCQ8f!#6{~!#6{~!#6{1!$n8$!%HW3i!%86CE!$yN`DQ3`Q!&##+9F!$rGE9F!&\a%!$qQE!uO&!$p9$0O2S9GQ1Vf1f!#`G%!$pH&3!#B&2pB!$o;+f0Q1Wp+01_p+0!#Z@$cO!#:7$!#:=~!#:=~!#:=1S9H!{/~!{/~!{/4!#EDY!%?RE!%%4+!#4U%I!%d='!sc?9I!#E~M!#Ie%!t2'Q1V!#Tt+!#F8~!#F8~!#F8{:!#;5+JQ2E!#I[&TQ9>!#KF+K!s/'L!#Ou-Q1s!#Os39M!#Os/!sk,!#Oc%9N!#QZ8[O2S9O!#QZ/\!#M-4]O2S9P!#Nn2Q!#QZ2^!te5R!#QZ8^O2S9S!tr3T!#QWYfQ90O2S9U!u;,fO2S9V!tE3WO2S9W!#QP1h!sF,XO2S9X!#QP4Y!#QPMkO2S9Z!v`3!%b#,S9[!~_,9KfH!'+-$9\!~l$QQ2PfO!s9&]!s},a!w\5bO2S9^!s},_!&AvRg01QAS9`Q3y!%9D,yQ3w!%9'%O!%9b&!sJ6v!sJ-!&wj,9a!%9V743f!&@I@5?!%9[15Q5CO4!&A/J0f8!%OY,9b!&?z,48!&AK13Q5EO4O4S9c!%90~12Q4\Q4F!%t`&^Q5HO3S9d!#>n'e!%52Y!%PjN!&=Q%9f!tD+gQ4WO7S9h!tLZ5GQ5PO7S9i!v:`!tv/7:!%9S+9j!s}m=!s}-k!s}l5J!s}-l!s}c!&8u'2Y!s}-m!s}l1e!s}-n!s}+!sf@!%|X-!&9S+j!s5$HQ!%9:+5Q1!'Wg&O3S9oO3O3!sN&4^Q!s6%S9pQ9IO3S9q!{s,!s{3kQ4\!sS%r!sS$!#?V&!%R4~!%R40Z!s+$!&:I0!#6ML!#;'$65!#9,0s!#jF%4Q1bf3f2!#VD$tQ!%RH$>O2S9uQ6f!%RN+!%RD%!v;$!#Q6&f9Q1cf:!#Q4+f;!#Q/'v!#BL-!sS+Q1d!&0=$S9w!sG,!#}$,!s+S!&9Lsf0Q1Vp+02!%nm$S9x!s6&3!#:|'2!u6$yO2S9z!#;9+cO2S9{!sP$!se%!%;{Ep+01b!#VI%d!#oi&23Q9{O2S9|Q1MfPfTp+0!#o3$i!%<IRGS9}!zC$4i2a!'9~%!#D{$a!#Di,H!#E;,!#Fg~!#Fgci2b!u;&!s=%b!s+$!uA%!#N51~OCQ1xQ9DQ30O2g02?US:0!s6%!#GD_9JQ9LQ9MQ!#F519OQ9QQ9RQ!#DYU9UQ!#CNF!#B{0Q!#Bt,Q9]Q!#BB&!&F&N!s%'!%j[8m!s+$nQ18O1O2S:1!%Tt%7zO2S:2O3S:3!sX%g02NBS:4!s1&kS:!#XH$dO2S:6Q6\O3S:7Q6lO3S:8!%kD&:9!#CI,!tG$!sh$Q:6Q!t+%:!%V;0rO2S:;!%V;$:<O3!#C{0!sP-80O2!%lv87{O2S:=O3Q5<!#e[%!#DW$S:!&_G&!s/,9!#Dl-O!%m-N?!#D&+!&_T,S:?O4!sB+5E!s1+!&92$=O2S:@f?!sW/AO!';h/!s+-47!sP/!s205!t\:!t5%?O2S:B!sW/O4S:!#FND!u-+?!#FN/:D!&`Z5!t@1>O2S:E!t@3F!&b[-!t89A!v'1G!u^1!sm%H!%p@Y!&_cD6b!sH+!&^~H!%oz[!&]I,6dO8S:I!#BA_!&\z%!':+':J!suaNQ4FQ!#J:+:K!suC5O!#J\}!'31':LQ5SO7S:!'<3Z4J!%Y~:BO6S:N!%Y~D!vVC!#Fh+!$8%$9!$3y%:O!u;+P!u3Z!&_:<CO6S:QO7S:!&_:tDO6S:!w;$!&_:`!#H34:O!#74$`!#I:/2\O1O3S:U!vN+!&^:C!#jXD!#N-D!&`iD!#NPK4O!#LR+:!&_HC!#Lt,!ti;!sj-!|S\9q!ta+X!#e<Aq!wY$!%_s&!#Lf2S:Y!#Lw4O!#L{~!#L{%i2c5__x1!sw%ci2d!s5$!&`D$di2e!s5$!'=g$e!s+$!%xj0B012\S:Z!#Aj\1qQ5^Q!&`c=AO2S:!&`c/S:\Q!&FL&!sE%]!s^&!#NK$>f@!#x\&f@Q1bf6f5O2O3Q:[Q1RQ1ofE!#pl$!t/%DO2S:^fGO2Q1VfD!&a70CO2S:_fJ!s:%:_fL!#`4%bf;!#NG%CO2!&7a%Q5YQ:^!s%&!tm%!t'$`Q:`!#j],!#O]&BQ1cfCQ9>O2S:a!#O`$D!s5&bO!#l:-:c!tD%:cQ30!#ri5!s+~!s+$!#P,lc!s+$d!s+$e!s+$!&be5S:df0Q9xQ9z!ve$h!#O?&24O2S:e!s;$!#OT'27O2S:fQ9{!sP,p+01bp+01c!#PX,1W!&bfH!t$+!#PI$<fPf1fS!#PO$\p!#vf&`p+01f!#Pc-4HDC1!s,%0!#PqRU!~6$4!#NH,!#Pc~!#Pcu!s+$!#PX;O3O6Q6}p+01N!%_Q3f}!%f90S:gfrO6!$/-MV!$&B<!$1H>W!$1H3`Q!$0_/YQ8_Q!$/%PQ!$-|$9?!$-8$!$+,O!t9&9CQ!$+6FTQ9C!$+1G!#|'~!#|'~!#|'~!#|'2_!#=0%!#eLF!#{sP!'wS,!#{i~!#{i~!#{iz!#[K~!#[Kg!#@ME2Q!#uf,!#suf!#s:D!#r6D!#qoD!#q:D!#IUD!#p$D!#oKD!#nnJ9p!#mq+9rQ3_!#mX~!#mXx9sQ9tQ!#l~=9vQ1bQ9wQ1T!#l;~!#l;TQ!#iu&!s+$!#@,~!#@,~!#@,>!#i\$C!#=J$:0!s1%!#iW~!#iW~!#iWK!zuH!s%+!#h3:5<O3S:hQ!#gr35<!#hq'iO2S:j!#j?8:1!si&kQ!#iK,l!#ge&!s/+j!#gn;!#cDD!#6uD!#acD!#a6D!#`a}4JQ5S!#_0D!#^F^:NO7S:m!to[QQ!#^l$!#YqC!#\j~!#\jN!#\5~!#\5Pp!#ESG9p!#\2Ao!#;Q~!#;Q=c!s+$d!s+$!#[k5S:p!#3xY!#[M-@O2S:!&>20:r!&UX+!sE$!+Jf&:t!#[D%=f?O3S:u!s5&?Q1bf5f4!#[S$q!#[++BO2S:vfD!#[I$Bf>!#[5%[!#[\$!s0$I!#[?'9Q7_!#[8&1qQ:v!s%&!tX%!sr$wQ:w!#[81f@Q1cfA!$'l,B!#[2%xO2S:y!#[$%y!#[$~!#[$0!#Zt~!#Zt/S:z!#Zn':e!#ZG{!#ZE2!#Z@pR!|H$!#Z@~!#Z@~!#Z@H!#YoSX!#YoXY!#Yo0\Q8^!#Y]O9@!$`LA!$g&5~O3O1S:{!$cN-!s-$`g01OV!#Yc+!'AX&|Q9Dp+01@Q9HQ9~O:!v=UT!#fD-O!$gtG[!$e@A\!vY1!%$G'Q!$gG4]O4eg02I<S:|!sV%O2O6!s$1g02I]S:}!s_/!%%g%FQ8dO3O4S:~eQ:~g02Jd!sm$!t4'RQ97!&:_%m!tX$!s/%!%&P'!%'5&!%'u'!%+/+N!sA4F!%&`+!s$1S;0f0O4Q!tr+RQ97Q;0O4S;1eQ;1g00LUS;!$j`$>!%8q%!&5A$S;3!%cg3!sD&RO2S;4!%:C1!uy$O!%:F%S;5!s^6ZO2S;6Q1ap!%$e';7!sN5!&=T%lQ1^O3O2S;8!sY&P!sY%9!sY<n!sY+:!sY&O!sY%;!t\6FO2S;<Q7GO3S;=!sG64O2S;>Q1aQ8E!sm%?Q2HO2S;@O2S;!vB$BO2S;CO2S;DO2fTQ;2Q;5Q;!{c$J!s4$7Q;Cp+01I!s4$9Q;Bp+01H!s4$;Q;Ap+01G!s4$=Q;@fL!s1$?Q2Hf!uw$4!s$/!ts,;3!~&$!$rn&N!$rn;Q!s1,@Q!$s+2p!%<i,!$s7%!$m+,!s6%:{!$r[H;EQ8>!%@42!y<%96Q;EQ8A!sD46!sD-S!sD48!sD-Q!sD4:!sD,7yQ8KO1S;F!sL4<!sj-R!sD4>!sD-?!xT$S;G!sL&2HO2!s$/S;HeQ;Heg02L2Q;Ep!$vM'1!$9&$M:S;IO2S;Jg00I2S;KQ12Q;IQ7@Q8>O4Q3iQ;JQ!s=+1]Q8A!s=6gQ8S!s=6lQ8Q!s=6nQ;F!s=57!ue$!s=53Q;GO4Q3TQ;J!x?3S;LO3S;MeQ;MQ;!#wn+Q1MO2S;NQ1VQ1MQ2_O2S;O!#x7%R!$Y:+!~t$P!$EA$1R!$sy&!,$5&2ZO1O1S;QO1S;!sQ$SO2S;TO2S;U!sq3!|i$V!sq&AQ1uO2S;WO2S;X!sQ3QO2S;Y!sQ&Q!&\^$;ZO2S;[!sQ3PO2S;\!sQ&P!$GB$;]O2S;^!sQ/!{h&!+KO$;_!#v/+B!#v/&;`O2S;a!s[0!#;|4!}%$O3O1S;bO2S;cQ1VQ;b!#w/$;dO2S;e!#3V%fO2S;gO2S;hO2S;iO2S;jO2!~i$NQ;O!#BU%!%8~-!t_'!$_L$Q!$I;+A!zm'kO!%7p,@Q;kO3S;leS;mQ;l!%9+/C!%9++!s}$!s=-3S;neS;oQ;n!%9/<TO3S;p!si/DQ;pO3S;qeS;rQ;q!$dA+DO2S;s!$dA/EO!$_c3FO2S;!+y[2;u!$dA2G!$dA3;v!$dA8GO2S;w!$dA1;x!#\w0!#qo-!#]'$!$fS6\O2S;y!u80!+vS+!$eM/!u'$z!u'3_!u'5{!$h,04!tv3!%8jZgQ9!|D$!%8`,!y|$!%8`&9XO2S<!'=}%!ya&i!vS,YO2S<1!#Mh2S<2!$f/MlO2S<3!xN3mO2S<!%7q+<5!#_\$fFQ3FO1!#tj0!#mfK!#^`1:7!#_T23vO3S<6Q:<O3O3S<7!&wbS!$F6$8f;!$F&,!s2/!&wb,S<!sM$!s^/3!s7+40!s]/S<9!sn%!sS/1f5!sH/:!sF+5?!sb1;O!&x5H!t-27!+\y/<<!s{/O!+#7G!#qFEg!sHC!#ZT@f!$?e,;O2S<=!#[4&!#_OYVQ4RO7S<>!sgZ!$;zK16Q!+UR$S<?!$:G&<@!$gB$<A!v4`!$?_4<=O!$?_%!$?L'!uVD!&v}~!&v}X!uk@!%+<$!uU+!#`<4!#`@~!#`@%!#teQ!#7y$5Y!#6:0BQ!,?O$;f8!#Ay$4a!#^q&4a!$;F$VQ1bf5!$;$%!{]$C!#^q&!+R$11Vf;!,0F0!s+_!#]jf!$ba+!#]I$9{p!#]<%!#]7RMfMp!#\|&!#\w6!+Qlh!#[8$!%Cx~!%Cxv4Q;2Q;UQ;j!s/$PQ;TQ!#C]$!#C0$!#BR$;sQ;uQ;vQ!#@v2!$3m?;yQ;zQ;{Q!#?\U;}Q!#>[F!#>,&!$3m3_!'ZTsEQ6C!#5d-E!'Y#HS<D!'Y&'Q9Gf1O2Q4c!|84WS<E!$k4'4Q1WO2!s0$p+01nO!'X}~!'X}~!'X}7!yvO:Q1sQ;RO2S<F!,4z+;R!#GL';!#GL'S<G!s/'H!%0T/;!,;i4<I!#GM/;!%-`2<J!%[BJ^O2S<K!#I9/_!#KK4`O2S<L!#F{2M!#IF2a!tw5N!#KK8aO2S<!,Cx2<P!#ISYiQ<1O2S<QQ92!t83ZO2S<!w6$!#IP,kQ8w!#IC4S!#ICMn!vC5!'Xq,S<T!~63<G!$%s+8~!sb3eO2S<U!se,V!#uBM!#Ic2!#IZ'xO3S<W!s=&6k!sF';!sI-y!#]X'!#IvE!#I=9!#Iu-!#G}0!#I,/Xf;Q!#Hp4!s+441!#Jq:S<Y!sA0!#ILA0!#IL0Z!sq1[!#IOj!#GgD!#FcD!$&+:P!#D8F!+G'+:!#H4$!+r<&!$cxbX!xb$=!#H',\O3S<]!#H-1S<^!t6`!#JJ$!#L>'S<_!#I$~!#I$~!#I$@!$d8-;QO1!+A8A!#I8~!#I8,B!'XkN12Q<BQ1RQ1qf<O2S<!$\>$qf>O2S<aQ1Rf@Q1Vf3f:!$$+$VQ1bf:Q<CO2S<b!#I/2!#I2/;S!#I2~!#I2X!s+$Yf0!#8E'27O2S<c!#@u%5!#dg$<d!s6&6!%,'+5O2S<eO2S<!%mf,fO2S<g!sP$!se&WQ1M!%,1I27fPp+01kp+01lp+021!$#p`!'YE-!$#p-!#Bx~!#Bxt!$#p<!#J8$XQ;i!s/$VQ;W!#J8~!#J8~!#J83!}dH!,?L+Q!'maD!#;/D!'k5-`O!'f7~!'f7/Q4h!$1l=!%6]Qc!'b`$p!$1M&!%6GX!#SH:!#L<~!#L<{p+01E!|;&[Q;h!s/$YQ;Z!|;~!|;~!|;3Q<DQ<Ef0Q9z!yE'1h!#QF~!#QF~!#QFd!#5+~!#5+f!#4~?!$Nu1xQ!'g[>!'eDf!'av[6sQ!'aIaLO7S<h!#G0~!#G0y6v!#FJ~!#FJ'!#hPK6wQ6xQ1Rf;Q!'_[,=O2S<i!'_^+!'_T$6|!#EL~!#EL7!#gL/!#E='3O2Q9{Q9y!#:|N23!#gN$Y!#:x\!#4H$!'_d~!'_d~!'_d4;2Q;^Q;g!s/$\Q;]!#:s~!#:s~!#:s:x!y7$!xZ$!#:s~!#:s~!#:s~!#:s~!#:sIQ!#l3W!+FJ,6D!+EpO6FQ1Vf1Q1p!#e4/!+E_1p!%W_%<j!yW~!yW~!yWE!~\&aQ;f!s/$_Q;`!~\~!~\~!~\<:f!$V{+p+01_!~a~!~a~!~a~!~a~!~a~!~a%!#E1:!+S%M27!%EE+<k!#Ef,<k!+RLY!-<G$!#3h$27!#3h>!zY,O2!ze~!ze~!zeJ!#3o%eQ2!$Q@$cQ;d!#3o~!#3o~!#3o91V!$Hc9bO3O1S<l!+=r$<lp+01Z!#44~!#44~!#44~!#44~!#44~!#44g4!#44,m!#44-m!#44Z4!#44,4!#44?<l!zW~!zW~!zWEO4!$]k8!+rd'2OTS<n!$]m%O!$]m;R!s1,AQ!$^'6!$]x,!$^6%!$S;,!s6%;b!$]pH<oQ8=O2S<!->\%<pQ2_!x:%!$UW,<nQ<oQ8@O2S<q!sO&qQ;S!sO;IO2S<r!sO&r!,TI$!sO8JO2S<s!sO&s!$u9%!sO7KO2S<t!sO&tQ!-X3,!sO2LO2S<!-WF%<u!#;e'!sO5ZO2S<v!sO&v!{$'!$^X3<weQ<weg02PXQ<oQ!$^S%3Q1!sD$xQ;K!s4%Q8=Q2_!$]-$!s=0@Q;S!s=6IQ1uO4S<y!s@4JQ30!sW6KQ1pO4S<z!s@4LQ27O4S<{!s@4ZQ24O4S<|Q3TQ<xO1S<}!x}1S<~O2S=0eQ=0Q1^Q2HeQ2Heg02Qa!zh&P!zh<S!s1,BQ!z~7!zs-A!zh0CO!&YM<!sT$!&YPKQ<}O2S=1eQ=1Q;2g02RjS=2!$m'%V!u:&Q!u:<T!s1,C!uP8R!u[4!u:&D!u:BB!&[dL=3Q;Kg02T2S=4Q3dg02U8S=5Q8CQ8E!$bH%!&x{%=6O3S=7Q7\O4S=8O4S=9Q1RQ!uj-!su$Q!sp$Q=5!&xa&dO3S=:!s^&;O4S=<!s^BVQ8EQ!t>%=!s^&>O4S=?!s^BX!s^,@!s^&AO4S=B!s^B!&v{,sO3S=C!sc&DO4S=E!$b/$=FO2S=GO2S=H!$a}$!#F\%!%S%$!&uo3!&mO$=I!&Fq$=JQ9AO2S=K!$z>$!sd%bQ=KQ=6O2!%=?$!$bi1D!$bi'SQ8qO2S=LO2S=!+o,'!y0%=MO3S=NeS=OQ=N!$bb/E!$bb0D!s=-3S=PeS=QQ=P!$bb<VO3S=R!si/FQ=RO3S=SeS=TQ=S!$>=+!v<$U!$>=/!%b`$!$:</!vg$V!$;u1=W!$>=2I!$>=3=X!$>=8IO2S=Y!$>=1=Z!$Ar58BO2S=[!$Ar+8!&v[+!wa%!,G4%S=!%eU%S=^!$Au/8B!te5_!$bD0!sn$`!t[1ag02Y^S=b!y;6]!xy%!y8$c!%YS$!sp%=cO2Q=`!s~'!yw7_!sb+!s_$!vs1!$C<JaO2S=d!w}0!,;'+9{!wp3e!wp3!-[:4=f!wp9dO2S=g!wp3h!$C/YlQ8zO2S=iQ<!+sp&9PO!$Bz0nQ9S!v63S=j!$BzL2!-YC+9!-Y2+=k!#H&-fJ!$e5$=]fM!&L2$=lQ2PfP!s3&mQ;!$C&3hO2S=n!sw,o!$'O'!%9IM!$C322!$C<26kO3S=pQ:;O!$Bu+!#v81!+tt$:O2S=q!&/A859O2S=rO3!&0}$=s!#vg3!$fbN=!$Ap,=tf=!$BA+!s@-!+_V1=!sk13!s7+5?!sv1u!sS-<:!sM,A!sM1v!$fZI!sq+<!s1+:@!tv1!$D%H!s=:!$@ZE!&Di-!$Av/?!xA%aO3S=w!$b}I!t>F!&Ff/A!&Ff+=x!t24EO8S=y!,f|~!,f|+!$gHLA!+yP&=z!#Pw&={O8O8S=|!txZ!$k6,!tVC3`Q!tF-}O8S=~!w\`9fQ4F!+zL,>0!u;D!#TT9bQ!,e?]4QQ5Q!$$S^!%OQF!sd:<@Q!&0AF!$Ib~!$Ib~!$Ib<!~`/4D!#Y8%8EO2!$Ie7S>1!$&J~!$&J%!%MB:!&%{5!#:qV!#Gw'1bf6!$kr%7!#@t'!#AG$6y!#;|%>!#<,%!$m&&^!#=}/>3!%Mb+?!#<X&!#FF$f=f>!%3x$5^fAO2S>4!s3$[fC!#T`$5[!&&/&5[fGO2S>5!,c],!,c`3>!#IH%!tN/!s+n!$KLf!%LD-!,cm:p+02:Q1!,WR$p+028!$K[$>6!s6&9!$K[+8O2O2S>7!w#$hp+01j!&$\&>8!#@v+iO2S>9!sH,!s:$!sq$!sk$!t@&!$K~G!#G%72:!#G%0fLfQf1!%MH$fp+01np+01op+024!$LJYO!|B$4i2f!&P1%!#`8$!-jc$b!#_~,!#ap~!#apn!$LU-!u<%!#b&/g02ZOS>:Q!#Qg%g02[0S>;!|I%Q9A!'+w$><O1S>=!s<&!#Kb4U!#LF+>>!sC$cQ9AQ9=Q>>!#Kt%Q1x!s3,!%m4&Q28!s;'Q=\!#^z+!'/f+!t3-V!t3-?!#N:$>!$x;%>@!#M&/g02\0S>AQ!sN&Q1V!uA&2S>!$W-$!s7%!t57W!t5-C!t5&D!#K1$>D!%oB$!t5-WS>EQ!sN&Q><!vV'!#O#6X!t#-F!tf&T!v$'g02]=S>GQ!sA'!sr+!ts8Y!}H%H!su&I!sZ&I!vw+9=Q!s<'!sj;Z!sj%J!|_,Q12Q>:!sB$!~4,JO2S>KO2S>LQ!y/+>K!u2$O1!#V&+[!xf&!s_+!sZ$MQ9=!sD%>M!xu&!s5/!t~'S>NQ28!s@,S>O!#M\%>MO!%A>-!sd$\!t3,LO2S>PO2S>!-F,%>QQ>P!wj,S>RQ>A!s[%!sN%S!sL$P!&$h%!'~s$!st'!tH$!t4']Q>!yG$U!xk&U!xk0S>VQ>E!sN/W!v:'T!v:$!xy+p+01^!t2,NO2S>X!xk0S>YQ>G!sN%>XO2S>Z!sr'X!sr/!tf%_!sr,OO2S>[O!wF$_!st,\!tD&_Q>[O2S>]!sc,`!sc,!vD$S>^Q12f<Q20Q3DQ!-~E$!}h&=\eO1S>_!wE+f7O2S>`Q1Vf7!sK&S>a!#]^2SO1f1O2S>!,pn'p+01QQ>bO3S>ceS>dQ>c!#]P/T!#]P0S!s=-3S>eeS>fQ>e!#]P<eO3S>g!si/UQ>gO3S>heS>iQ>h!#XQ+UO2S>j!#XQ/!,M0+9W!#V>1>k!#XQ2!,M34>l!sJ&<!#=]-0S>m!#]-/<FQ<HQ<IQ<JQ=[Q=^Q=_Q=a!%A&I21!,qR$<j!#V]12!'533!u$224!u$3!#ZP7!#=e$n!#ZP0!#ZMS3BQ3C!#D;-!#X1\=r!$t0&]!s8'p!$t935Q12Q2UO2!$tA%S>o!#io%!%?>Q!#WE$!#W+'!#W8<!#V404Q:@!sI%!sU4<X!#V<2!$tl@!sj2!tM5!#WO'=uO!-uI6!tG+Zf=Q!#XF&!#WVx=zQ3`!&9,+S>p!#Lv+I!su[!&\Z+>qQ5P!-;TF!%>be7=O1O2S>r!tK+s!#R]H!s=8g02]c!uwVxQ4F!vn,O6S>t!#PFH=w!&yk,j!sr'DO3Q>rO3S>!%vn'!vj[5S!$'xAG!#XW0>v!#V9^!#USF!sd::Q!twA<?Q3`Q!${+M!$z>D!#Vc~!#Vcv!#V]1=6O2O3Q4<!%},,!#Vc/w!#V_~!#V_Pi2g4__p!&Z&$g!#9XY1Vf;!#D#,f<f;O2f!'>I'Q1RQ65f?O2S>xQ><g02^!%5r&>y!#Ll-f9!$z:$>z!#Gd$!#La&f3O2f?!#LO,1RfBQ1V!-:n&!t0&D!s0$fF!s@%<!s@%VQ1bf<Q7T!&YE,!&;l/S!sG%!#y7'!#>2-!s+b!#Vt~!#Vt%!s+$g!$PV-!w-${!#Vm%=!-;|%SQ1TfM!v-$f!#E`$Q1SfM!w|$f!#pc,nO2fM!s_$!sq$!${YLfUfQfLfZp!#WD&4!#WI$!%FSXN!{j$!$8h$!#U@~!#U@ci2h2H!&N:$hi2i2r!}z%ii2j2q!s>%ji2k2H!tF%ki2l2H!tF%li2m2H!t@%mi2n2H!t@%ni2o2H!ur%oi2p2r!sn%pi2q1q!s1$qi2r2H!$<,$ri2s2H!#3;$si2t2H!tQ%t!tc'u1!uR%u!$:/%!#aU&96Q=3Q8!|~$|!$&-0>|!{u,O2eg02V>S>}Q=3Q=7O2eQ3dp-0g02WCS>~!$+1&8O3g02W`S?0!$+R,g02XdS?1!sL-S?2O4Q!sv%?2O2n010!s#$20101eQ=9eQ;2Q=<Q=H!$+Q+=J!tn+=IQ1d!$'v&!$'8$!$&c$!$&,$=UQ=WQ=XQ!$$Q2!#}d?<KQ<MQ<NQ!%@FU<QQ!%?UF!%?,4!'rz1c!#MI'!#}{+S?3!#7;S!#Ij2p!&A~%zO2S?4!sE&?4!#I?+S?5O!-bON48!#ID1!sI5!#HV1!'G2,f<Q5B!#I2>!sj+5!'$O$5@!-aO9!sx-!#Hs%<!-a5T!&~Y\!'$5+6d!-\RbF!&~V/!#CqZJ!-\?^4V!#u6^<@!#u6^5I!#u6H!&CKC!-ZXf!-Y{D!-YFq!-Cm+!#t+0!#DW~!#DW7!#t2f9s!%a@$Q!-=z%?6!#C<&XQ12f;f<O3Q>xQ!'Ee$A!#CE$5Y!#s?&>`fEO2Q>`!#s2:Q1bf=!#u/%>O2S?7O2S?8!#u5%!#CEm!#CKr!#s;>6!#s;-4!#s;$?9!%@$'>nO2S?:!#s1+f!#s1%Q<U!s8,p+01e!sW$!sl%!$zGI6Q1M!%6H+bp+01jp!%@&%20!#rRY!-X7~!-X7~!-X71!s+$L!#?K~!#?K~!#?K-!#?,,!}zE?5!#>KK;Q48O4S?;!#>N?!%VK3!%Ul0<;O4S?<!#>Q5<Yf4!sQ0!#>D1!sn2!%U_~!%U_~!%U_-5H!#YIQ!#WDH!%UA3!#<9~!#<9~!#<9:!#`=%lQ5k!#Yv=!#<>~!#<>,!%T@]<`Q!%T+,4!%T+/4Q!%v2<SQ1bQ<b!#M2+!#;@~!#;@I!%T%;6O2Q?9Q?:Q<U!#:Q,!%vCH!#:T+!#:K71!/I1~!/I1~!/I1i!#U>6AO2S?=!$7j&!yB%?=!yB,O2e!#TA%=:!#U9'Q!#U4+;O3Q!#U//Q!#U&+;O3S?>!#U&+>!#U&5<!#U&$?Q=G!$ZU3!+6V2!'1K%S!'1K3p+01C!'1N1??Q!+6x2D!+5;%S?@O2S?A!':S,?B!'/i+S?C!#XF0?C!$[N,!#>1MT!u69Z!u68J!u61!u34K!+7H+?D!u0/E!tf%!vX%?EO2Q34!vf'!v`:\!tP8L!tPBM!tP+!'ff,!&aw4!#|]/=b!tS<]!tS8M!tSBN!u}-F!tV2S?G!#cJ&!v&$G!$ZE2!tX:_!tX8O!tXBP!v,;!$54/!v2&!#D,4!&wZ:!$%q'dO2S?H!$%q/!-M9+<g!$%q1?I!$%q2g!$%q3?J!$[D8gO2S?!0>:2?L!$[DYoQ94O2S?M!u-,oO2S?N!tE&<LO!$[Q/21Q<O!vO3S?O!$[QM4!v6,e!#^^+P!&z85=lQ=]fQ!&Al%PfT!$[P$?QQ9[!#oGT!s%-!$Z[77|O2S?R!$[C2=qO3!$Zo/:1Q=rO3S?S!sQ'7!$[`%!$&;'S?T!#`-&T!$Z}XA!#G8,A!#H?+!s=-!'`+;A!'`d%AO2!sc-5A!sc1!sA-!t+&3!t7,0!t72!s?+5!s1+:E!sv3!$'K?!tk3@O2S?U!t%%!u_4!sS-!t:%@!u24!t+<!uc%?!u7:!u=&1!%y~-!t5,B!uI5O4S?V!$],|!$&I+:O1!%'Y+?!#Gu+=yO8S?!-P{D!tQ\!'}F4!$^^'!$[Q'!/zV%?YQ!'}>/5N!s6$S?ZO3S?[!'|l-!#L\_!$_%%u!sr3?WO8S?\!#e|D!$]9D!$\=D!$[hD!#L6@K!$,S,NQ4G!v9+S?!/qX`?Y!#h4O!'i2,!yR;!$^$;:QO7S?!$'rC!'bJD!#h{<!'cN9EO6S?_!uT-!$Z44O8S?`O!'$Y~!'$Y;i2v5__x1!/t0$vi2w!s5$!/t1$w!s+$!#PIZ!s%5:qQ!$Z@&S?a!#HC+!s%$f7Q1cf@!#GP%bO2Q1cf<!s5&cO2S?d!&sn,2Q34Q:_!ss'e!#@~&GQ2HQ:v!#=j0fQ5YQ:w!sJ&!$[7&A!$GY&!'%j$@fAO2!s9+EfB!'^K+SQ1TfEO2S?g!'%Y$RQ:[fK!s0+MO2Q:[!s%-]Q:]!uU+fA!$[S~!uY&h!s;2!$'rr!'%--v!s+$w!s+$!-ZP4p+02<!#gX%i!$'~+!$Do&<O2S?jO2S?k!#ge+n!$[p&?l!#GT:2=!#GT7m!#N=2m!#GW3n!#I1,n!#I13oQ?mQ<4!tW-!#DL$=Q<!t_$p!sl,p!&%R%1mp!$,i&<!$]AM?oQ9AO2fOfRfUf1fXfYp!#iW&fp!#V7%22p+023p!'^`_i2x!$]0$9!#3L$xi2y!$]A%!#U,$y!s+$b!#Ts,!$]A~!$]A~12yi2z!ud&!$,p$z!s+$x!s+$!#jU0!'&]$=LQ1!#Si&!+du70!yE+q!y\,E!#Ts'rO2S?s!#N;6!$6t-!+d2<=L!za'!#Uf$t!#S\-u!tj/f0!s}8S?vQ>:Q?u!$Zo%!$_Y1!$Z_'xp+01TQ8tO2S?w!tC+!u6$x!tC/y!s[$!$_t&?y!$U2&1x!s3,!$_t-!s;&!$_t9!tN1U!#OV+E!#R-7F!}U-z!td/{!#Xd%|!#M|$?|!#R?/Q>AQ!sI&Q!$`=8!tV1VQ;t!tL6G!tL-}!tL/~!tL%@!#X2%@0!$Zw/Q>EQ!sI&!$`_6!tI1WQ;w!tI6H!tI,@1!tI-@!$_N&!$[A'Q>GQ!s<'!$a%5!t<1XQ=V!t<6I!z~'@3O2S@4!t?/5!t%%@5!$aP-!s<'!t9>YQ=Y!t96J!uO-6!|6-!su'>LQ>NQ>OQ>RQ>SQ>VQ>WQ>YQ>ZQ>\Q!$\w$>^!s+$_Q>aQ!$[Q$!$Z|$!$ZF$>jQ>kQ>lQ!$Y4[!#XUB2!vD$7Q2EQ?P!#<S%@8!$Y'2!0`K4@9!$Y-86O2S@:!#X:1@;!$Y1dQ1!#B]K!%2<2k!$Y:;<WQ!$Xq&!$Xs3S@<!#USL>!#QS,!s2/!/r%2>!#RM+!sM-O4S@=!s`%!t15!s`&4Q:E!t'2!sU'45!ss1!$YRB!t{;>!t{;A!sM/S@>O4S@?!#U%;!te+0!uZ3@!sB+<<!s1+:@!t+1A!#Tu'@B!#TuB!#NVD!#P9:!$ZAC>qQ5QO7O8S@C!#MBY>s!+5d$@D!tt[!$XEI!#Ug>G!#UW&?ZO3S@EQ9IO3Q4FQ!$X[d:NQ!$X-F!#S{B!#|c-!#QL\:!$:c-!$TZ&S@F!#yn~!#yn,!#Q%4!%+Fj!,A5&9Q1bf:f;O2O3S@GQ1Vf=!$Tm->f=O2f@!#ev'@HQ>4Q!$TX0!&Oo$1cf!#qs$S@I!#Q5$>!s5&JO2S@K!#:i,1!$Ty&4O2fAO2S@L!$T|-DQ1Vf?!/<P$!tR%<O2Q>5Q1VQ?8!#{u$65!s%&?6Q?6!#Cz$f=!$TgbS@M!sG>!#O|x!$8W>?!$T`-O!v+%V!#>H%SfO!$T`$!$v[+20O2S@NfO!#?1$21!#N4$op!$TmQWfMfSfNf\p!#|z&3p+026!#}#YOS@!%'{%!s+$!#Lq~!#LqW!s+$!#Lf$!&Ge0B212!/Qe$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!0lD$!$TI$r!s+$s!s+$t!st-uQ1xQ?u!#Li$:0!s1%!$9M_!#tFC`O2S@PQ2EQ9!#[=&@!+v:3c!#Bo4!+v:0!%Q5/!sF$S!#svY!&kl$S@TQ9ZQ8{!#sa-1mQ9!%#E,!t|'U!#saM0O2!$wi2!'7G,S@V!#sk5!'n}+V!sb&!#v\+S@WQ:ZQ:d!}P+7!#ZB$@X!%7A+!t8'7!#I2$Y!#Z?+i!#Z?&@!+w:$v!s;+7O2S@[Q=n!sP,p+01gp!&=}%!%79$7!']FPi!#Y}'8Q=nO2S@\!+8t3ap+0!%,z$e!~C'1mp+01np!+8t~!+8t~!+8t~!+8t/??fwO6!$0h8VO2S@]!$,`0@]!$_$/!$0h&=!$0h6>!$0h=>O3S@^!$0h'@^!$0h5?!$0h$BQ=F!$0h5?A!$/W,@_!tu2_!$/WLT!#R-/!$&o$X!#bA7H!$&o8!#SN$`!$/+-@`!$/+1?D!$-#6!#5_-!$-#/!tY-[!tY8K!$+JAL!$+J+30O2S@a!#<Y&!tm$a!$,o4?F!$+j;!#SG/!#7VK?HQ?IQ?JQ!$'OU?MQ!$&^F!$&@73QQ=]Q=mQ2PQ!$&5j!'}^'?RQ:;O!+fD6!0FF+!%]y&=qO3S@bQ=r!#SE,O2S@c!s|&@c!$&#7!#}3D!#|&~?[!#zA3!#z<-!#tM~!#tM>!s+$v!s+$!#t;r!#t/'?dO2Q!#sH'!#pX~!#pXO?iQ?kQ!#ow$?n!~-&d!#nl3!#n_m@d!~e$fQfT!#n_~!#<K&!#kh$f!#:S,!#nI~!#nI~!#nI'!s+$!#n>T?s!#mZC?tQ!#ld%t!#g-%!#ld&?x!#QD'Q9=Q?x!#7r%!t#$!s3'!#l+/!s;%!#l+2?z!#<C%!$=D%@e!#8c/Q>A!sI'!#k62?}!s`&f!#9a$@f!#jJ4!sI%!#jJ/@!,T#%!#i^11!sP21xQ@4!s:%@4!#ho/!s<&!sJ&6!s4+!#h-~!#h-b@7Q@8Q@9Q!#fz~!#fz5!#f3,!#auf!#a2D!#`k~!x0$@E!#`<:!#]s~!#]s~!#]s/@GQ!#]@1@KQ!#\T,!#[-~!#[-LQ!#Xf~!#Xf~!#Xf~?t!#Xf+t!#Xfz@PQ@QQ@RQ!#WgU@TQ!#W3F!#Vc@@WQ:pQ:zf0Q@XQ@YQ@Z!#U\u!#UO$!#UM2!#UHp!+3|~!+3|~!+3|N!#UH>XO2S@g!#SQ1g!#UH7@!#UH6A!#UH=AO3S@h!#UH+h!#UH5B!#UH$EQ2!%56,?B!tZ+?A!%A6$3!%56b!|Z~!|Zc!#oiZ!+PA4h!$TQ3qO3!'oq%!,9=;7~O!,9=3:2O3!#Q|4i!#Q|&i!$T}P!#{K%!,8}'7!,8}/@j!,8}2:GO!%V}65Q:FO!%6$B?Q9b!,7Q7!,9[%!,72A?!,6y0f?Q!,9&$O!%X4Z!,7#D={!sH,J!#wH$!+N<C!&,T[!$Lv,=}O8S@l!#zIb!&,#/@!,S<`!,7&$!$x5%^!$P=/@n!t$aH!,8{0@o!suC!+VID!,78[6b!+Uc$@p!t1D!,52C!$Q+E!+UD~!+UDz:XO8!s$C!#]%~!#]%=!$$Sm2Q4wQ5^Q!0j31:\Q5YQ!,0D&S@q!$Q-'@O3S@r!$Q1-6f@!$Q1,6fA!$Q1'4wfFO2Q1RQ?gfH!s0%:v!,09'vfL!$|g$:_!s%&!%:F$CO2S@sQ@s!#>j+!$%[$AQ:xO2Q:aO2S@!$EO,O!$QS}!s+2!#_v~!$$X8!#F]'!#u>1Q@\!#Fc7!#F`P!$QT$8!#l^7h!$QT1@u!#u]3]p!#ub4!#G;-!#G4ST!|O$!#G4~!#G4~!#G4C!#Do~!#Do~!#DoH!#3|M!$CT1?SQ<7O!%u$S!$@'+:?!$@y,5Ef>Q@>O4!,U%<!$Ad:5!#BZ/1!tBADO4S@v!#Cp3>Q@AO4S@w!$DY=!s63:E!$B52x!#C{H!#BfD!#@FD!#?qD!+n4D!1,-D!1+LD!+mND!#>f~!#>fY!$CJE9pQ3a!%;LEO!#ak~!#akB!}xS>!#>0&<Q1bf3f=!$@Q$!#af%f3f>O3S@z!$?#$;O!&Dl&BO2S@{Q5!#>'$bf6Q?7!%l|'!%Pr4!#>9&<Q1cf=!$@_%|O2Q@JO2!#TG+!#=x~!#=xg!'KR+!#=f$=n!#=V,!#]6\u!,nx,]p!#],9!#<pP!#b}$!#\~~!#\~~!#\~D!#\s7TO2S@}!$qX/!#\x%}!y{,!#\x,C!#\x6D!#\x=DO3S@~!#\x+~!#\x5Ee!'$D/g02^d!st/3iQ1!sw&O2SA0Q=8Q3iQA0Q=;!s/'>!s/'A!s/'DQ3TQA0!&uN-SA1O4SA2eQA2Q7lQ11Q11Q;IQ12O2SA3Q13O2SA4QA4Q11Q!s7$p-0f0!sM+p-0f1g02_mSA5!-hO%;KQ1>Q13!+j?+!&x?$W!&x?;Z!s1,I!s1,Y!s1,X!s1,HQ!&x?-JO!&x?@HO3O1SA6!&xBGf1O2f0O2O1f2O4O2i2{1yi2|1si2}1kn200112{00012112|12}i2~1ai301n!sD&~!sD'{13!$CC$~SA7Q;K!v\%Q;K!vW%!&y=$O4!+m?+SA!x4%4!sS7AQ1sO4Q1{O4SA9!sN=V!s{4:!sS=X!sS4;!sS=!-Bk+!sX0<!yl$4O1SA=O3SA>O3SA?O3SA@O3SAAg02cD!-nX&!$eK$dQ1WO2SABQ8EQ>>!st'p,4Rsd!&@{&8EO2SAC!s4$3!t?+2SAD!&Az2EO1Q?wO2SAEO!&@d,CQAEO3SAFeSAGQAF!&A{/FO!&A{/E!s=-3SAHeSAIQAH!&A{<WO3SAJ!si/GQAJO3SAKeSALQAK!$Ih+GO2SAM!%?0/HO!%sX'Y!$H,1AN!$J'2J!$J'3AO!$J'/>!%>{2AP!%^;M!tv+_O2SAQ!tv0!1<v&TQ!+8V/!tv$R!tv3b!tv5S!$K{0^!tv3!-C&ZjQ<RO2SA!-C&,j!#7P%TQ8w!s1+!$L5$!&ug%A!&|K2AW!$=;E!+gn$TQ@N!$KJ'AX!%`Z8!+8_L!#jK+!-A>06kO!-A>4SAY!#LnK:!%xRD!0iO'2f:Q!0iE,!s<&3!sG,6!s1+<<!27`2O!%`[f!->sZ<@Q4R!%u'^!%w5F!%_N~!%_Nv!0|`$!%ta=!+#1~!+#1+!{iK4b!#aO%;O2Q<iQ1RQ5]!2%?$q!s%'VQ!2oS%AZQAZQ1Sf9!#I|%!-:8&!&cl+SA[!#It]!#Ib`!%2\87!%sC$<dQ<fQ!+3Y/!+3SJ!%_2'!+3V/!#I<P!#GP$!%_'~!%_'~!%_'1SA\Q!#=c$!#=6$!#<X$AMQANQAOQ!#;>OAQQARQASQ!#9|UAUQ!#93F!#8wd12Q!#8L??;!+k-+E!+j10!#zR5!%r%7!sK1;Q41!#zR$!#97'!#]P2!t?'<9!+kJ4SA]!%rC~!%rC~!%rC,!--p'O7SA!%GSC!#\y~!#\ywmQ3`!%t/+!-MK+^!#Oy$_!#98~!#988!%qSs5O2O2SA`!+FD4QA[Q>z!#8y~!#8y?!%q68<c!#8uY!-qD$!#8xhGSA!#Xu$!%q$~!%q$~!%q$2;Q!#W9CR!#W9;U!s1,D!s1,!'Ph,!'P],C!#W9/EO!#W9@C!'PRLAb!/,88O2SAceQ!s&'7lQA4QA7QA9QA@g02a2SAd!#S{+ABQ>>Q1{p,3Rdc!#<04g02@8SAeg02bHSAf!t7'Q1{!#Ma%!#UP$!#BG%gg02B2SAh!'W9%Afg00k1SAiQ1Sg02bbSAj!sj,!sb&!#SR%!%<]'AkQ1{Q1s!s?'sO2O<!#=b~!#=bzQ!'fo2!#;Z%!#;O'!#74?9IQ!2]6-!#6a:QAg!,x\~!,x\~2125!-~b%!#{I0!#CS~!#CS~!#CSh!#A`~!#A`N!#@o~!#@o~!#@o=XQ!#@u%!#vj%!#@a~!#@a~<aQ!#@Q5SQ1bQA[!#nM$!#@Y~!#@YTQ!#?$~!#?$~!#?$99!#?$>Ab!/@d3O2SAleQ!s&'!#=-+:QA?g03]bSAm!#=-/8E!#zy'!$|#/T!$6G7D!$|#8?rO2SA!%`c,SAo!#jt2ACQAD!#6n_!$3<:=dQ=eQ=fQ!'\`U=iQ!'[|F!'[^-!$3<4!'['X!#e]=!$Q9%=Q=sO!$PC,Ap!sX&Ap!$PC-SAq!$3fM@j!$3f2!#Tb@@w!#TbC>!$P6&@?!#T],@=f>Q!$2[&SAr!#9dB!$Nhf!$NAD!$MlD!$3JD!%K6:LQ5QO7SAs!sgZ6b!%NO$At!#:lC!u<D!,zzD!#<D~!#<Dv!#h-$!-W-'!#<94!#<C~!#<C/!$nn~4wQ5[!-|j2AuQ:rQ:tQ!,xm'5f?O3SAvQ!&]q$CO2SAw!$KR%EO2SAx!s3$qfGO2SAy!s3&IO2SAzQ:q!s%'sQ:sQ1Sf>!$4N+>Q@IO2Q?bO2SA{!#7y-|!$Kd{!%L~~!%L~2>6Q>7Q>8!%Av+j!%Av&A}Q!'R1-!%A1%9Q>9O2SA~p!'RA0!$58Mj!$Kf'9!#<E7i!$Kf1B0!$Kf,p+01^p!$KZ&!'RZ-!#YVQPSB!{t%!$5i~!$5i~!$5iCSB2!#?H~!#?H~!#?HK!#3RM!s%%!#?K@@b!s/&=rQ3vO!$hs/B3!sc&B3!#?V/B4!#?VK@!s6&40f@!#?O/4!sO::@!sO/SB5O!&<K<@Q47!-z[5!sq+B!tB1SB6!#@YC@!$Lz$B7!u0,8!sw,E!tj18O!$i|<!sZ'5A!tS39f6!sR:?U!sR3:!#At%B;!$MTe!#ARf!$N@e!$f$D!$iNB3`Q!3,4+B<!#@3C!$fwe!-PR~!-PRwqQ3`Q9r!#Ac~!#AcZ!%D|-!%Dvi:\Q@qQ!$fL05!$fL$SB=!#Aj'AO3SB>Q!-oD$EO2SB?Q1VfBf9O2SB@!s?$[fHO2SBA!s3&JO2SBB!&8b3VQA|!#Ad$7_O2SBC!#AR~!#ARu!%Fv-!#rk2!#AX'!#AC/!#A6$h!#A;WW!#A>,!#@j$!$eP,^!#@e'l!#@j\QSB!#?>$!$eG~!$eG~!$eGD!#Y1~!#Y1~!#Y1x!s%%!%';2!/=c'=O!&Xq&:!%';C81!%';4?R!/=G5BEQ!&ZF2!%+K&!t?/:Q:8!s]+SBF!#A{&!s/+E!#B+-O!%'}N@!$gE$!#?C'Ef@Q!#AY8!#@J$7!#?7-!s205Q!#AD7B7!#Bx5!#@w1B9f@Q!#@%+G!#Zw~!#Zwo!#@Ke!-W{[:L!'X=G!&R9E!-XE^!+0z\4QQ!&R\/!/1<:!#?6~!#?6SB!%#7`1!-RR$q!+,W1Q?fQ65!&Q?2>!&Q?,!/0X%!&Q?-6!&Q?$v!$Dc%!-Sr%1SQ1TfFO2!-Sy%fE!'9p&:^!/0M$!s0$NO!'V1+!$Df$DO2!$h:&65Q?g!s%&!$EH$EO2SBHQBH!$aW/!#Z}$CQ!/0>$cfE!%i,'!#[%'B!-UO%BI!%jN5!s+~!s+1!#A$~!#A$5!s+$!#[`/!#[N2!#A19!$i[O!#A1+<!#A33bp!#Z|/!#A=/!%Gw^W!}/$!$iw~!$iw~!$iwD<!#utBV!$4%8BJeQ!s&'!#uy+;QA>Q!#ut4An!#tx~!#tx~!#tx~!#tx2!#t1,!#rH~!#rH~!#rH6!#r%D!#qb~!#qb~!#qb~!#qb'p!#qb~!#qb~!#qbH!#qM-AvQAwQAxQAyQ!#pq9A{!#pO~!#pO~!#pO+Q!#mY~!#mY~!#mYJ!#7~~!#7~~!#7~H!{CN!#RH:6\!#RH'<6!s/'W!,}{'!%:WL@@!$+`&!#RJ8>!#lL'!#j0+!#Qd1@v!&T<+8!%9d%!$[756Q!%9:~!%9:T!#i%D!%9:f!/:U~!/:Uy!#i%D!%8c~!%8cr@yQ!%8D&6O2Q!%8:$!%8$2V!#NV%;Q?cO2Q@|O2!s5&7!#N?k!%7o~X!#MO+9!#M?,!#gEc!#M4+!#g<]!#7z$!#g9~!#g9~!#g9~!#g9~!#g9l!|~N!s%%!&j92!#ej'h!#ej0K!#g`3!/~7&:k!#gU&:iO2SBL!#f3&!s/+K!#f<;!#d9D!#co~!#co~!#co6!%d`E!#c1C!#}1O!/7[6!#z]~!#z]~!#z]9B=QB>!%aj%:^!%aj$VfC!4%V&:v!'3~'v!'3~$!-4j%!#aK$B!#aK+!%b&-!%ax%!#aA&@!,?Y%@t!#`s~!#`s6!#zi~!#zie!#`^Y!#`\7!#`Wp!%aB~!%aB~!%aBI!#`WDX!#`W9MeQ!s&'!#`W+<QA=Q!$mU1!$VN-!$mZ8QAeQ!$mP-!%BO&!$mU/!#jH+NQ!$mU,QAiQ1SQ!$mK5Ak!s96!$m=~!$m=~!$m=d!0dW,!$m=9BN!$m=~!$m=~!$m=;!$E'~!$E'~!$E'~!$D1,!$@&~!$@&~!$@&X!$?U~!$?U~!$?U~!%gD'q!''D%<!$?`~!$?`~!$?`]!#D%$B?QB@QBAQ!$>r5!$pF$|!'$M,!$>u~!$>u~!$>u4Q!$<m~!$<m~!$<mJ!$qAD!/Lo;O2SBOeQ!s&':|!#@w$!/Kg-g02dYSBP!t/&AbQ!%]]$A8QAAO3SBQO3SBReQBRQ20Q10!%]H$BSQBQO2Q1XQBSg02e_SBTQ1Og02ffSBUQ8;Q3eQ3iQ3dQ7\!s/33eQ3TQ3d!#Ri&SBVQ3iQ1?Q;IO1g02h8SBW!16`'1SBX!sF-QBWQ8MO1!s90X!s4>WQ8[O!%3?$!s9%!%fH/BYg02i=SBZQ7MQ;LQ<~g014[SB[Q1!%576V!s1,EQ!%5M6!%5B,!%5X%!#Ir%FO!%57@D!%57>O2QA1O5O7Q!w[%\dQB\g02jIp,2fxQ1OQ!w?%BVQBY!u?%QA1!t_-!u<0W!s1,F!uR8U!u]4!u<&G!u<BE!u<?SB]Q7q!%7N$Q7M!2hX%7M!5C&&=Q7M!5F=$B^p+01YQ7Og02kTQ8?Q7PO1SB_Q3iQ;IQ7!#GF%!s4,!{_&!s9/{!s40|!s40}!s4+8R!s/'U!sF,3s!sT/3t!s4+;G!sT'[!s/'T!sO,5:!s},!1Wk%!sB+7!t~07!tk07!tk07}!s40~!s4/80!s40!ug082!tL,Q!t~'F!s8'>!sO-6!s]07!s408!s409!s40:!s40;!s40<O!xg$!|r$3!s$aSB`Q3Tg02l]SBa!#5,$8Z!t<%!,n$16pO!,n$61[Q6nO1!sB+!,mt71[Q16Q6o!#3m$b!sS,!,mp&!,m_'<|!se31zQ!sX-!s=,!zV&!sB8{!s=9|!s=9}!s=83q!s=9r!s=9s!s=9t!s=9u!s=858!s=99!s=9:!s=9;!s=87!ve97!vI97!vI97!vI97~!s=880!s=9!w{982!s=93!s=94!s=95!s=96!s=97!s=9!wM98!wM98!wM98!wM98<!s=%!,uk2!s$cQ3iQ=4Q=7!s/':!s/'=!s/'@!s/'CQ3TQ=4!#3D-Q3T!%}J%=4O2!#3f$=4!~f%11QA4Q;IO2SBcQ;K!s4%QA<Q8[!uW%!s=0;!1gt+!sB4:!sB>9Q8M!s=68!sY/TQBc!#5K/9SBdQ;0!#B7%20Q11g02mcSBeQ10!/e\$2SBfQ;KQ!s9,Q!s[$O4SB!,8w%Bfg02nl!#=t+3e!#=w%!#@>,Q!#@9$B]!#>b%SBhQ!/fh&8QBgO3dQ3fg02omSBiQ14!1MT$4!5SC$!/]|$4f2O1f1f0!$JX&g030KSBj!0{y$Q!s/$1!$c_$k!#Id$!sN%QBj!2{R$!s/%0!$KB'4f3O1!sA$!,>2&BlQBk!sB&4O1!t$$!,E1'315f2!tO%f0n20!&'b&12!s-%0i312b2pB0131i322b1!s2$!s8%0SBmQ!uR4BlpB1131!s+$2!s+$0SBnf0Q1=Q7NQ1aQ7MO1SB!4e>&7!,tw'QBj!sK%O!s1'BoO2O3d!#ZI%uf6f5f4f3f2Q9<QBSQBQ!s+$!#Gr&!%S-$U!%S-;!&&x,GQ!#Bu6!#Bj,!#C$%!#B_%H!{d&!#B_:F!%S-LBpf0O3i331l!ve$3f1QBT!z+7hO7f0O6ON!2$_-g031YSBqQBpg032^QBdO1SBr!y\%RQ!3'&&Q7Yf0g033bg034jQ;Lg036!ym$rO2O2Q7\O3SB!1'0$!2#k,W!2#k4!tD%75SB!/rn&ZQBpQBdO4!2&=:UQ!#Dz$Z!2&=2!/fS$!u2$89!u2&uO2O1g039;SBvQBp!s_$g03:B!sG&wO3!2&n%O2!#ol$!2%D$!2'o/Bq!xn&V!xn<!&0s,H!y+8W!y74!xn&I!xnBG!xnNxQ!wt0!wI5X!wI8Q!wD+[QBx!wD@V!2-[%[!wD:xQ!w:%QBvQBx!sy&!w'9!2/rFW!t=&\!2/r8\!2/rJ!w^$!tK$!2/u5A6O!2/_;Y!2S1H!y=1X!y=<[!s1,J!s1,Z!y^8I!y=0K!y=BI!y=Ny!y=CZ!y=B]QBy!y=@X!w~&]!y=:y!y=/y!sy&!y=3!vr0Y!vr<\!s1,K!w08Z!w;4!vr&L!vrBJ!vrNzQBrf1!vr51Y!#<X$!vx&[!vxB^QBz!vx@Y!vx&^!vx11!vx'z!vx/z!sy&!vx1!}/G[!t5&`!}/9`!}/OL!}/;!w<9LO3O1SB{!}K=]!}KH!yQ+[!yQ<^!s1,!s<-]!yr8L!yQ0N!yQ+B!/{pHQBrf3!y586!y5-^!y5B!-?_&\!uI<_!s1,N!u_8]!uj4!uI&O!{tBM!{tN|!{&@\!ys&!2|=1!/~t&B|!{&/|!sP%!{&3!vf57!vf-_!vfBb!vf&]!vf<`!s1,O!v|8^!w/4!vf&P!vfBN!vfN}!vf@]!vf&b!vf15!vf'}!vf/}!sP%!vf0!~hG_!t3&d!~h9d!~hOP!~hQPO!2Ek?af1O2SB~!~hD!y?29!#LN$~!y6>e!y6&`!y6<c!s1,!-G,,b!s1,a!s1,Q!y60S!y6/8m!xzKC0!xz@`!wm&!3$01!0/t&C0!xz-C0!sP%!xz1!uv/f!uv&a!uv<d!s1,S!v48b!v?4!uv&T!|-BR!|-MC1!v2@a!v2&f!v219!v2'1!v2/!tJ$f!v2/!|+Gc!t1&h!|+9h!|+@=I!{r:;pO1SC2!{a=e!#;HH!x='h!x=&c!x=<f!s1,!#mA,e!x^8T!x=0V!x=+C2!#;PI!wy>d!vn&!3&i1!077&!u=%d!u=<g!s1,V!uS8e!u^4!u=&W!zTBU!zTN3!yn/3!uE%!yn/!ur:e!ur&j!sN$SC4!uu+=Q1a!#p>$C5!sH,O4SC6f0i341xpB013!t$1!sf3!v]+e!v]<h!s1,W!vs8f!v~4!v]&X!v]/=R!vIL7QB_!vI+7!uR%3TQBa!{b%!vN@f!vN&k!yB1>Q!vC%!s=%!2Zl&ef0O1QC6QBmQ!#[z'QQC5!#[r&P!#[r2Q!#[r'C5!#[r/!#9@&!#uC$P!#uC,PO2dO3QC5O3Q9<Q1>QC5!}n$!u79h!u7&!3-8$SC8!u:+@f0!s?,O4i351b!xQ$5f1Q7Qf0O6!s{;g!s{&l!v41?!#4@%!s=%O4g03;E!#55Ci!ss&n!#558n!#55?>J!#>%LZO3O1SC9O1SC:!#5L:k!#5LBf@Q;2!{k1!vr-!u'&!32F/!3n&N@O:SC!0J2/f@Q7RO2!uc$H!uc1!sC%V!sC%!uj9Y!uj%<!#8531YfB!#FK,!33,9SC=O2f0Q;2QC;QC=g03;_!uEM!z?$f@Q7[Q3fp+01Nf8O?g03=4SC>!u9+1`Q7XeSC?O2SC@!#3N/h!#3N;k!s1,!#T',j!s1,i!s1,Y!#3N/[!#9D+<!#3IGg03=RSCAQB`QC?!#E6$!#EP&!%yB0j!%c{7ZO!'vC@[!'vC'O1SCBf<QC?!&7,%>QCBO2O6!w|&C@QCBO3Q!v[+A!0Po%7U!6EJ+7U!#3%$!vr$CO2SCD!vr0i!vr<l!s1,[!w08j!w;4!u9&\!vr,9!#=8H!vm&C!vm&C:f=QCC!um,:!um/DQ!}h$!0Ue,fB!0UD$CE!#Iz5[!zz%F!|=4B!|=$SCG!|@=[!#J/$SCHO3SCI!|C3D!|C-l!|C5SCJO2!#7>%!y88l!y88\!%j51CK!y;4]!+Rm&CL!z>%>!tc%!#^/$!uw2\!yc'MO3!#7z$!'lD%AV!wz$X!tn,!+[y-^!zG-Q!sb'2`g03>!s^%!s[%!uN1AV!tz'CLO2QC!&l,'>!v7%Q1a!-fT4]O1QA!wQ$NO!&ka,[QCNO3SCOeQCO!&lu/^!&lu0]!s=-3SCPeQC!-fA=oO3SCQ!sf/_QCQO3SCReQCR!$Qd0!$LQW!+T4'9!4xz,p!-B{$Q!+5m1!5W=00!--X4<!--X??jO!&kb/!&k_X2DQ>nO2!tw,!-=c%!,+I%!&k\-2FQ@:!u&4!$NQC!t$+I!uy5J!su,!$Nv>>{!s_3!4[I-!$FEL!173~!173~!173~!173y!$L}=!$Ls~!$Ls'!${LT!17$F9w!#85,!s+S!$Kgl!$zg+!&i-$P!56R&p+02!0Y`+2P!#91$!s5'AO2SCS!sJ$!s\%!&iLI@!#7S$2!0Zl'2QQCSO2!${>+2Fp+02G!&WfS!xg$!$MX~!$MX~!$MXD8QCKp+01QO6QCEf1O6Q;2QCIQCJ!#Nr&H!#=W1!#?s8\!#b|&p!#=[$!#AR%HO2QCG!#N`$XQ7]f<f1g03?3f1Q7[!#H=$f0O5O2i362Hr!sd$!,%g$pO4O4i373A10pB2137i383A1!}H$38!%3C$i393Hms!s9$!v@%ui3:4__rc!s:$:!sw$9i3;4Hinv!s4$;f1f0O2n211100001012!s/$!#:c%ui3<3Hf!tZ%<!sSE=2H!~T$3=!sRC!s+$_!sL'0!sL-134000i3>1e!u-$>i3?5Hacc!uQ%?i3@4Hac!uK%@i3A4Hsok!s4$Ai3B3Hf!xR$3Bi3C3Hv!s3%Ci3D5Hpin!sk%Di3E4Hsc!vl%Ei3F3Hs!sx%Fi3G3ShD!u=$Gi3H3ShL!s3$H!t|+0!uv;I3ShW!sS$I!sSEJ3ShP!sS$J!u~7!sS1K3ShI!sS$K!sSEL3ShS!sS$L!sSEM3ShZ!sS$M!sS?212~i3N3K3!$6O$Ni3O2K5!s2$O!ucEP3K2!s3$3P!taEQ3K24!sS$Q!sSER3K2!tU%R!sSES3K2!|b$3S!sSET3K27!sS$T!sSEU3K19!sS$U!sSEV3K!5MF$3V!sSEW2K!t#%W!sREX2K!s~%X!sR=i3Y3HK'!{T$Yi3Z5Hmas!|O%Zi3[4Hh63!s4$[i3\5Hcbr!sR%\i3]5RDval!s5$]i3^7Hdidx'!|U%^i3_3Hpo!s3$_i3`3Hhm!s3$`i3a4H!s_'ai3b3H!6He$3bi3c6E!6Hb'3ci3d5!s5,di3e2!sQ&ei3f4!6IV&3fi3g4Hta!~>%gi3h6!t[%!uu$hi3i5Hop!,9$$3ii3j5Hhold!s5$ji3k5Hbits!s5$ki3l3H!#@b$3li3m3H2!vd%mi3n3H!1pb$3ni3o3H!5RU$3oi3p5!t?$!s5$pi3q2HM!s2$qi3r2HK!s2$ri3s4reg!t7%si3t4!tE+ti3u4!tb+ui3v4!sv+vi3w2o!#`i$wi3x1m!s1$xi3y2SV!s2$yo").
Qed.
End Walk.
End FXG.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
