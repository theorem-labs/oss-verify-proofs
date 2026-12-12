(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import If6_5I.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_If6_5 () := KReplay.lz_vm "#$G|I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!sd>3na!t'$5stdpp9bitvector;definitions2bv00K!t-=N02!sD=8positive!sKI3!tx<6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u7G1!tmV4D17b3J6U5If6_16KREGS6C9!soT3J6S:InffastCtx6ffx_of!vOf<InflateState:is_lenbits!t%s;is_dist!t&$!uvY8ISLayout<codeptr_addr!w\_3IS6:is6_LENFIX!sqc;is6_DIST!srY!waGcode!wa{!t&$!waXU!zY/MEMINV!vj\D6U6Segs6u8s6u_segs!~vm7arr_len!vas9ic_outbuf!#5<15Logic2eq00C8!tBUPropExec4getrK!#7rC1!#7r=Z!#7M-!tj-4True01C!t'@4BvWf!y2V2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!vZ83and00!s^<2le!sB>t!t>=pow!vL@1!y:us_window!|se8MEMI_win!#4a^8InflRod67ROD6_LO!ssnHI!ssdCtx68IMG6_TOP!z:Y6MemRel5cellsK!#A`?2!sEA1!#42qget!xte9ifp_win_b!sre:!yh$map_P!~iA;bv_unsignedC!}g8notK!#CrB2!{jfifp_d_PW!y2ZSymAux3sep!#3';>pow_pos_nonnegI!#6><!#4O<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!#4Qr7is_bit!|9=!#Ky$1I!u?5:ZM!s1';!t{%!t^$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#O'<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#6\<!v>%!t8J5!wL<8B!uN&!sH6!zY-CZ!sT$Checker_soundK!#C8:1!xC=bool!#S@-!sF81!tZA=!tZ0C!{3<4f!yv5!ts'x00I!#E,T6CatSim6msteps!#Epamkst!#Ice7s6u_rom!#C7<eqb!twV7CatExec6wbytes!#Uk:?!s<26BvBase=Z_to_le_!sc%!tj<sub!#9|X9!#GD$Tac6reg_in!#6yA2!z2B!#616!#7A:2!}'D5Psatz06!sOK!tLO!#B0f;!#:[%Fast6x_la!zIX!s|?5x_end!s{r7x_wnext!#KF?3!z+<4lxor!#NKc5zaluwK!#^c?5Instr5aluop!t_>8eqb_spec!#6/;7reflect!#62-5Lists7ListDef6Forall02I!#CT[Ex28sidecond00C!snac_denot!~4c3mkEC!#Jx;app!#3=cNoVals!smc2F0!uadF0'K!x'i1!zUG;branch_!sX$5K!{vc4expr03!snj2!snj1!vpj5!vpT!u8k;!snj<!#F}E!#E`E3!#]\d!#RV98eq_ind_r!#B,^3rdn!#SCC1!#@TRbytes_le_to_Z!#YA_!sq&read_at!w5E4!#IOH1C3!#Vr$7tactics<f_equal_hel!#TN<7add_0_r!sG<9mod_small!tyE7!y0d6szwrap!#W6_>!sj%32!u,'!#;u@1!#;,_9scs!#;-h=!t^%_of_rev!#Mi73and!t~[!t7,7pins_okI!#3\h!#O&=pro!t~\!#35-vv!ujc8vb_go!#=|e8f!soj7rg!so$!#C3_6region00K!slg!{pa7flat_ok!#C2<snd!t0`6sok!t/@fst!#7~J>Riscv!sE+8store_ok!#af<to_na!~Dd>symex_!t=+!#6R4;ZifyClasses;rew_if!~p$!#Wf2Peano2le!#_?7!sk/5mkrel!uO=of!uO$!sF24Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!#>A8!ud%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v`E!#K-e8!~P&!#3Ac;!yZ&ou!#S^W!$/x2fastC6!tcc4RVal!#45_9sym_state01!#5l`sentry!#5lb!sl&!tZa!uK-!#SV`3run!yOd!uH$!t]%!#6D;6length!$;:=N00!#u7@5bv_eq!#9D`regs_ok!#9#a_reg!#=Adchanged!sndsr_pins!uJ`5sr_i!#<6ainv!vyc4s_pc!sh`9mem!#G`^!v-+_log!#9B76!#P]$!#n\9x!$?5f<!$?5$_frame!#R2;tra!xdb6s!$%#Z!z@0:!#j@$_sub!#UbE7!#pA75False00".
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Lemma cpn_in : forall x n f, f_in (cpn x n f) = f_in f. Proof. intros. apply cpn_keep. Qed.
Lemma cpn_hold : forall x n f, f_hold (cpn x n f) = f_hold f. Proof. intros. apply (cpn_keep x n f). Qed.
Lemma cpn_bits : forall x n f, f_bits (cpn x n f) = f_bits f. Proof. intros. apply (cpn_keep x n f). Qed.
Lemma cpn_len : forall x n f, f_len (cpn x n f) = f_len f. Proof. intros. apply (cpn_keep x n f). Qed.
Lemma cpn_dist : forall x n f, f_dist (cpn x n f) = f_dist f. Proof. intros. apply (cpn_keep x n f). Qed.
Lemma cpn_ob : forall x n f, f_ob (cpn x n f) = cblit (x_window x) (f_from f) (f_ob f) (f_out f) n. Proof. intros. apply cpn_cblit. Qed.
Lemma cpn_from : forall x n f, f_from (cpn x n f) = fr_add (f_from f) n. Proof. intros. apply (cpn_cblit x n f). Qed.
Lemma fset_len_id : forall f, fset_len f (f_len f) = f. Proof. intros [a1 a2 a3 a4 a5 a6 a7 a8 a9]; reflexivity. Qed.
Lemma fset_len_fields : forall g v,
  f_ob (fset_len g v) = f_ob g /\ f_from (fset_len g v) = f_from g /\ f_out (fset_len g v) = f_out g /\ f_len (fset_len g v) = v
  /\ f_in (fset_len g v) = f_in g /\ f_hold (fset_len g v) = f_hold g /\ f_bits (fset_len g v) = f_bits g /\ f_dist (fset_len g v) = f_dist g.
Proof. intros [a1 a2 a3 a4 a5 a6 a7 a8 a9] v; repeat split; reflexivity. Qed.
Lemma fset_from_fields : forall g v,
  f_ob (fset_from g v) = f_ob g /\ f_from (fset_from g v) = v /\ f_out (fset_from g v) = f_out g /\ f_len (fset_from g v) = f_len g
  /\ f_in (fset_from g v) = f_in g /\ f_hold (fset_from g v) = f_hold g /\ f_bits (fset_from g v) = f_bits g /\ f_dist (fset_from g v) = f_dist g.
Proof. intros [a1 a2 a3 a4 a5 a6 a7 a8 a9] v; repeat split; reflexivity. Qed.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : iff_pre s6u_segs is6_LENFIX is6_DISTFIX ROD6_LO ROD6_HI IMG6_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (ffx_of s c r).
Local Notation IN := (arr_len (ic_input c)).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr is6_LENFIX is6_DISTFIX S (is_lencode s)).
Local Notation DC := (codeptr_addr is6_LENFIX is6_DISTFIX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation KR := (@KREGS6 sp ZP S I0 P0 WB X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV s6u_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).
Let Hret := ifp_ret C.
Let Hzin := ifp_zs_in C. Let Hzain := ifp_zs_ain C. Let Hzout := ifp_zs_out C. Let Hzaout := ifp_zs_aout C. Let Hzst := ifp_zs_state C.
Let Hsc := ifp_scalars C. Let Hcodes := ifp_codes C. Let Hcodes_b := ifp_codes_b C.
Let Hwin := ifp_win C. Let Hwin_b := ifp_win_b C. Let Hinp := ifp_in C. Let Hinp_b := ifp_in_b C.
Let Hout := ifp_out C. Let Hout_b := ifp_out_b C. Let Hrod := ifp_rod C.
Let Hsp0 : AddrU.img_hi <= sp := proj1 (ifp_sp C).   (* [comment removed for export] *) Let Hsp1 : sp + 160 < 2 ^ 63 := proj2 (ifp_sp C).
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
(* [comment removed for export] *)
Let HalZ : ZP mod 8 = 0 := proj1 (ifp_align C). Let HalS : S mod 8 = 0 := proj2 (ifp_align C).
Let HI17 : 0 < I0 := proj1 (ifp_hi C).   (* [comment removed for export] *)
Let HWpos : 0 < WN -> 0 < WB := proj2 (ifp_hi C).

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
Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
(* [comment removed for export] *)
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
(* [comment removed for export] *)
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- Z.lxor (if 0 <? ?a then 1 else 0) (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec 0 a); [| exfalso; mlia]; destruct (Z.ltb_spec b 1); [exfalso| discriminate];
      first [ mlia
            | match goal with H0 : Z.lxor ?o ?k < 1 |- _ =>
                pose proof (Z.lxor_nonneg o k) as HN; assert (HE : o = k) by (apply Z.lxor_eq; mlia); clear H0 HN; mlia end ]
  | |- Z.lxor 1 (if ?b <? 1 then 1 else 0) <> 0 =>
      destruct (Z.ltb_spec b 1); [exfalso; first [mlia | rewrite ?Z.lxor_m1_r in *; unfold Z.lnot in *; mlia] | discriminate]
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | rewrite land1_mod2 by lia; mlia | idtac]
  end.
(* [comment removed for export] *)
Local Ltac kr_destr HK := destruct HK as (K2 & K10 & K11 & K12 & K21 & K28 & K30 & K31 & K8 & K18 & K19 & K17 & K20 & K24 & K25 & K26).

(* [comment removed for export] *)
Local Ltac frs Hr := first [ reflexivity | eapply reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.

Lemma srcn_src_ok : forall fout fr n k, srcn_ok WN fout fr n -> 0 <= Z.of_nat k < n ->
  src_ok WN (fout + Z.of_nat k) (fr_add fr k).
Proof. intros fout [i|i] n k H Hk; cbn in H; [rewrite fr_add_win | rewrite fr_add_out]; cbn; lia. Qed.
Lemma srcn_ok_adv : forall fout fr n k, srcn_ok WN fout fr n -> Z.of_nat k <= n ->
  srcn_ok WN (fout + Z.of_nat k) (fr_add fr k) (n - Z.of_nat k).
Proof. intros fout [i|i] n k H Hk; cbn in H; [rewrite fr_add_win | rewrite fr_add_out]; cbn; lia. Qed.
Lemma srcn_ok_le : forall fout fr n n', srcn_ok WN fout fr n -> n' <= n -> srcn_ok WN fout fr n'.
Proof. intros fout [i|i] n n' H Hn; cbn in *; lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma wtripA : forall SV m ob w i k regs,
  KR regs -> MEMI SV m ob ->
  getr regs 6 = zw (WB + w) -> getr regs 29 = zw (WB + w) -> getr regs 22 = zw (P0 + i) -> getr regs 7 = zw (P0 + i) ->
  getr regs 5 = zw (P0 + i + 1) -> getr regs 1 = zw k ->
  1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x438)) : word) m s6u_rom)
              (mkst R (if k =? 1 then ((waddr! (AddrU.f_inflate_fast + 0x46c)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x438)) : word)) (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6u_rom)
   /\ KR R /\ getr R 6 = zw (WB + w + 1) /\ getr R 29 = zw (WB + w + 1) /\ getr R 22 = zw (P0 + i + 1) /\ getr R 7 = zw (P0 + i + 1)
   /\ getr R 5 = zw (P0 + i + 1 + 1) /\ getr R 1 = zw (k - 1) /\ getr R 13 = zw (P0 + i + 1) /\ getr R 9 = zw (P0 + i + 1)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 22; 29]%bv = false -> getr R q = getr regs q).
Proof.
  ltac2:(KReplay.run1z (kr_t_If6_5 ()) [] "#/@pp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000PS11Q11g0010S12g001NS13O2Q12O2O!s?$mS14g002PS15g002nS16Q!s%1g003SS17O1O1S18O1S19!s2%:O1S1;O1S1<O1S1=g0048S1>Q14Q15Q!sM'?O1S1@pB1000g004ZQ12!s%%g005hQ!tH$6TS1A!t?$!t7&BO1S1CQ1=O2S1Dg0079S1Ep,2spp,2ZPp,1Sp,2I0p,2P0p,2WBg008Bp,1sp,1cp,1rO3S1Fg009KS1Gp,1s!uk$:fS1H!s4+<BS1Ig00=OS1Jg00>ZS1Kp,1Sg00?f!sM%O4S1LQ1IQ1JQ!sC+AA!sC,Mf0O<S1Ng00B]g00CfS1Op,3mem!u$$g00E2S1P!uj%FDp,1cO1O2S1Q!uC/P0f7f6f5O:g00G^S1RQ!vt$H8S1Sf2g00I9S1TQ1Cg00I\S1U!vP$A!vS+VO1S1Wg00J:S1Xg00JVS1YQ1CQ1WO2dO3O2g00K9S1Zg00L=S1[!vX$f5O2O1O3Q!t@$Q1Sf3Q!t6$Q1UQ!w^&A!t7/\O1S1]!s2%^Q1XQ!t4&^!t4&Q1ZQ!t&'6!t&34!t&-!t#%!x[$_O1S1`O1S1a!sx-a!sx3P0!sx55!sx-!ti$b!sh-b!sh67!sh36!sh-!t\$c!sh-c!sh0!sk+8O2!sV$7O1!su37!su-7O1!sr-!sV'!sw'f8O1O3g00LZS1dg00M5S1e!sN'f9!wx$MQS1ff9g00MmS1g!vX'!wS&h!wl'9O1S1iO1S1jO2S1kO2O2Q1dQ1eg00NJS1lf<O2S1mQ1ff<Q!zN'NhS1n!{3&2S1o!s]+!sN'QO2!tU$PBQ1O!{k%g00QMS1pg00RZS1qg00SgS1r!{[-p,2ra!}E/!}n;p,1CfAf@f?f9OFg00U5Q1Of@!sC$!v$'g00V8S1sg00VWS1tO1Q1og00W6S1uQ12Q!u9/vO7g00XH!t}+Q1pQ1qQ!tn]OB!t2$dQ1eQ1lf0O2S1wQ1ff0Q!vO-eQ1lQ!t]1f1O3S1xO2Q1fQ1x!x%'6Q1;!x+%yO1S1zO2O2!#5y$i201ipB1120g00YTQ!#3P/!tz%!#39/CfBfAf;O;!z:$dQ1e!s>$g00ZaS1{Q1<!t}%|!tR&|!{#'!xG&!xI$[KS1}!z~$@fDf1!w6$[dS1~Q1?O1O3O1!tl'11x!tl$1g00\F!w$og00]Q!th'!xk&oO4f2fBg00^RS20Q1hQ!#7c&O2S21!uH$lQ1hO2S22!wH'!sH+!sE'g!s_33!w5'!s+%S24!sb'!sp$5g00_:S26g00_VS27!sf/f1O3pB0!v+$22HapB0122S28Q25Q26!so&!t10!sF$9g00`:S2:p,1S!xw$9O1S2;O2S2<!s\%p,1SO!u='!s@%=!s4%g00`kS2>!sb$2;!yF,!u7'?Q!v=&U!#7R&A!#5c$2@O1S2AO1S2BO1S2CO2S2DQ!vL+2C!vF2!sH%E!t/3F!uU&!v'%2C!u},!uw'G!uw1E!uw3H!tq-:O1S2IO2S2J!tY-I!tY3!sH$K!tY3L!tY1I!tY5M!tY1K!tY3N!tY'G!y&,O!tW,!s=,!yX1!sT-P!tc3Q!tc0!sQ'!ti5R!ti1P!ti3S!ti%g00aKS2T!t@,U!vG-T!tn8!sT/V!tn3W!vS1T!tn;X!tn1V!tn3Y!vY'jO2S2Z!vS-j!t],k!tL3[!v<1j!tF5\!tF0!sh0!sF$]!yT-;O1S2^O2S2_!v3-^!v,3!sH$`!tY3a!v#1^!tY5b!uy1`!tY3c!tY,!|g%dO2S2e!tY-d!tY3!sH$f!tY3g!tY1d!tY5h!tY1f!tY3iQ2:p,2ZP!#35%j!sP%!s9$O2Q!#3E&Q2>!sL,!tT3k!#H]'bcS2lg00cCS2mO1Q10Q2mO1g00coS2n!sK%dMS2oQ12f2O2S2pf1g00dkS2qQ12O1O4S2rg00eIS2s!s8$g00egS2tg00fKS2u!s;'g6S2vg00gUS2wQ2wg00h5S2xg00hUS2yQ!sQ&Q2vQ!sG$Q!sB$i9S2z!sB;]S2{!tt%jHS2|!uO$lO2S2}g00jkS2~g00kRS30!sA$7O2S31O4g00l5S32O7S33Q!t,9Q!t$$Q31g00lUS34Q!sk&!#Bh%2S35O4Q32O7O7S36Q1~Q2wO1Q36O8g00m<!s|,xO2S37g00m^f0f2g00nPS38g00njS39g00oJS3:O2S3;Q1RQ!s9%jf0f2O2Q3:O3dg010V!uV%f1O3O4S3<i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!z&$6i274__x2!s4$7!#Nc&dQ!#@v%f1!#@u/f!ug$=Q1ff1f2O2O2S3>!zY-6!s+$7f0Q1ofUfHO3i287__arith!tM$8i297__sat65!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>!s7%70!s7$>i2?!s7&1!s7$?i2@!s7&2!s7$@i2A!s7&3!s7$Ai2B!s7&4!s7$Bi2C!s7&!tx%Ci2D!s7&!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7%8!tx%Hi2I!s7&!tx%Ii2J!s7&!tx%J!#E==BO3S3?!#3|$3?Q!#E$$!sT<CO3S3@!sT&@!sT$g0115S3AQ1D!s%$dg011OS3BQ1Og012RS3Cp,2fxfBQ1TQ1<!#FI,6!#O/&6!#P<06!#?q,AQ18O1S3DO1S3EO1S3FO1!s$%S3G!s1'!s$,S3HQ1XO3S3IfGg013SS3JO5Q!tT'0Q39Q1=g014^S3Kf!#Mr,!tn4A!tw3!t?9L!t?&MQ3In010!s#$20000g015;S3NfG!#PT-DO2S3OO1g016=S3PQ1sQ!#K`$!w41EO3S3QO2O3Q3JO5O3!w^$N!s+$!#P@&0!#P@&W!tS&RO2S3S!#Q%-WBfEO!#Q%/S3T!ss&!sm4^!sm&UO2S3VQ!sO=a!sO&WO2S3X!t>&3O!t5,S3YO1S3Z!sg;b!sg&[O2S3\Q!sO=c!sO&]O2S3^!t8'Y!uG/!sa;!#SM'O3S3_O2S3`Q1Zg017:S3a!xj/!sj@AQ1VO1S3b!sr+cO2S3d!u'>UQ3D!sT+eO2S3f!sT&4Q1CO1S3g!#7G&17WS3hf0g018^S3iQ3gQ3_Q!s/&]!s/'R!s/'[!s/'e!s/'c!s/'W!s/'UQ2lQ3gO1O3!s$1S3j!}j$9>S3kO3S3l!u3,2!#7C$mQ1SfDf1O2O3!#7@$i2K1qpB112K!#O`$!s$1i2L1RpB012LO2f0!#3A%3Q!#@Z%!{;1FO3Q1zO2p,5HWposQ21Q24Q28Q29Q2<Q2?Q2DQ2FQ2GQ2HQ2JQ2LQ2MQ2NQ2OQ2QQ2RQ2SQ2UQ2WQ2XQ2YQ2ZQ2[Q2\Q2]Q2_Q2aQ2bQ2cQ2eQ2gQ2hQ2iQ2jQ!#@>&!s%33iQ2mg019^S3ng01:JS3oQ12g01;3S3p!sM$s!s%7t!~^%qO1S3rO1S3sO1S3tO1S3uO1S3vO2S3wQ!st$Q!so%3uO!s1'1tO2S3xO3S3yO3g01;\S3zO2Q2lQ2mO1O3S3{!#B%&Q2nQ12!s+'oQ12f3O2S3|f7!s;'!#A~$!s6,!sQ-7O2S3}f6!sK'O4f7!s2,O4O4f!t02!sc-4O2S3~!sW/!t2,!sG$5O2S40!sG/S41O4f2!t1/Q!#C\%Q2t!#A\8!#C>7!#B2@2}Q2~!#B,+3EO1O2S42!#B,%S4!#BrA42Q34Q31!#B]'!#BZ'!ts;!t\L`O!tT,4!s}m!#:0$BO1S45O1S46!t5-!u4ni!s}-8!s}c!#Fp+8!s}-9!s}m!#h-%2S4:!t,+;!t,,!snF!xp'S4<O8!s$,Q37Q3<pB212!#Ci$!#C^$5!#Fw$!#Fo$i2M4__x3!s4$Mi2N4__x4!s4$Ni2O4__x!sV%Oi2P4__x!s^%Pi2Q4__x7!s4$QQ!#4H7!#G['6O2S4=Q1ff6f0O2O2Q4=!s%&1f!sG+>Q!s%$!#Nc-!s+>!#H:'!s+$M!s+$N!s+$O!s+$P!s+$Qf0fZ!#]Y'!#WE'!#U^'!#_|%ZPQ1ofMp,:Hdistbits0p,9Hlen!s2&6H!s/&3HS0p,4HZP0O=!vn$!#Fh$!#F]$:!s+$;!s+$!w@%!sJ%>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$JO!#a2%p,2WBO2fDQ!#r}AQ1F!um,!v#,LQ1MfEO<!#>=/F!#>=&h!#>8$4?O2Q1Z!t-$!#?H3!sS+UQ45!#>j&4@!sX'ZP!sX?1_!sX+A!sX&1S!sW@6!#@S$4B!s_+CO!#oC+I0g01<HQ1F!#DQ%4D!t}>6!sj+E!sj-P0g01=^!sj-F!t^A]O1!so+G!so$g01?3!sg%1S4H!se@2@!se-I!tV&LO1S4J!s^:2d!sT&K!sT&MO1S4L!sT;;!sT&M!ti'@JS4N!#pN&4O!tl@3DO1S4PO1S4Q!sn&R!tD&hO1S4S!sd=3E!uM+T!sY%2CO1S4U!sY;j!sT&V!sT&dO1S4W!tm@!#95$X!t7+Y!uZ+hS4Zg01AFg01BMQ!ug&!#cJ+3!s9'!xQ%[!t5AB!wj-\!tm%4ZQ1L!sk1]!sk>A!sk1^!sk,M!sk1_O3!wS<b!sh-`!wM&U!x8+aO3!#FV6!s$'Q!#R<,Q3BQ1O!#P\'HQ3IfMQ!#Pp6Q3KfI!#K#+Q!#P,5Q3NfM!#P$-JO2S4bO1Q!#O{<K!tz$!#Ox:!#O`3!{P$!#O`,4c!w1/3VQ!s72!#O0&4b!s],S4!yg$e!sO0\Q!s72!#NX&4dQ!#Ml93`Q1ZQ3a!v5/!sH2d!s|3f!s7%3gQ!#Kp'!#Kg$J!#Kg-!#Kb<!#K]'E!y2,HQ!#7>?IQ!#7'?IQ!#6p>IQ4CO2Q!#6<3IQ4EO2Q!#5h3IQ4GO2Q!#5A3IQ4IO2Q!#4y3IQ4KO2Q!#4c3IQ4MO2Q!#4C3IQ4RO2Q!#3u3IQ4TO2Q!#3Z3IQ4VO2Q!#3D3IQ4YO2Q!~M4IQ!~5$!}x4IQ!}`$!}K1IQ!}3$!|~D!so/J!wTAJ!wT@J!wT:J!wT:J!wT:J!wT:J!wT:J!wT:J!wT:J!wT:J!wT:J!wT:J!wT:J!wT7J!wTG!#5R=LQ3IfQ!#5R;M!#5RDQ!#5R-NO2S4f!#5R?O!#5RPO!#5R2g!v5/3VQ!s72!#5R'f!#5R-hO1S4i!sO0\Q!s72!#5R'h!#5RCM!#5R>!s|1f!s7%!#5R4N!#5RQ0!xc,L!|]AM!|]@M!|]:M!|]:M!|]:M!|]:M!|]:M!|]:M!|]:M!|]:M!|]:M!|]:M!|]:M!|]7M!|]H!sm/N!w3@N!w3:N!w3:N!w3:N!w3:N!w3:N!w3:N!w3:N!w3:N!w3:N!w3:N!w3:N!w37N!w3E!#4h=PQ3IfU!#4h;Q!#4hDU!#4h-RO2S4j!#4h?S!#4hPS!#4h2k!v3/3VQ!s72!#4h'j!#4h-lO1S4m!sO0\Q!s72!#4h'l!#4hCQ!#4h>!s|1f!s7%!#4h4R!#4h\P!|<@Q!|<:Q!|<:Q!|<:Q!|<:Q!|<:Q!|<:Q!|<:Q!|<:Q!|<:Q!|<:Q!|<:Q!|<7Q!|<F!sk/R!vk:R!vk:R!vk:R!vk:R!vk:R!vk:R!vk:R!vk:R!vk:R!vk:R!vk:R!vk7R!vkC!#4#=TQ3IfY!#4#;U!#4#DY!#4#-VO2S4n!#4#?W!#4#PW!#4#2o!v1/3VQ!s72!#4#'n!#4#-pO1S4q!sO0\Q!s72!#4#'p!#4#CU!#4#>!s|1f!s7%!#4#4V!#4#\T!{t:U!{t:U!{t:U!{t:U!{t:U!{t:U!{t:U!{t:U!{t:U!{t:U!{t:U!{t7U!{tD!si/V!vQ:V!vQ:V!vQ:V!vQ:V!vQ:V!vQ:V!vQ:V!vQ:V!vQ:V!vQ:V!vQ7V!vQA!#3E=XQ3If]!#3E;Y!#3ED]!#3E-ZO2S4r!#3E?[!#3EP[!#3E2s!v//3VQ!s72!#3E'r!#3E-tO1S4u!sO0\Q!s72!#3E't!#3ECY!#3E>!s|1f!s7%!#3E4Z!#3E\X!{Z:Y!{Z:Y!{Z:Y!{Z:Y!{Z:Y!{Z:Y!{Z:Y!{Z:Y!{Z:Y!{Z:Y!{Z7Y!{ZB!sg/Z!v7:Z!v7:Z!v7:Z!v7:Z!v7:Z!v7:Z!v7:Z!v7:Z!v7:Z!v77Z!v7?!~i>\Q3Ifa!~i<]!~iEa!~i/^O2S4v!~i@_!~iQ_!~i3w!v,/3VQ!s72!~i+v!~i/xO1S4y!sO0\Q!s72!~i+x!~iD]!~i?!s|1f!s7%!~i5^!~i]\!{@:]!{@:]!{@:]!{@:]!{@:]!{@:]!{@:]!{@:]!{@:]!{@7]!{@@!se/^!uu:^!uu:^!uu:^!uu:^!uu:^!uu:^!uu:^!uu:^!uu7^!uu=!~5>`Q3Ife!~5<a!~5Ee!~5/bO2S4z!~5@c!~5Qc!~53{!v'/3VQ!s72!~5+z!~5/|O1S4}!sO0\Q!s72!~5+|!~5Da!~5?!s|1f!s7%!~55b!~5]`!z~:a!z~:a!z~:a!z~:a!z~:a!z~:a!z~:a!z~:a!z~7a!z~>!sc/b!u[:b!u[:b!u[:b!u[:b!u[:b!u[:b!u[:b!u[7b!u[;!}Y>dQ3Ifi!}Y<e!}YEi!}Y/fO2S4~!}Y@g!}YQg!}Y250!v%/3VQ!s72!}Y+~!}Y-51O1S52!sO0\Q!s72!}Y'51!}YDe!}Y>!s|2f!s7%!}Y5f!}Y]d!zd:e!zd:e!zd:e!zd:e!zd:e!zd:e!zd:e!zd7e!zd<!sa/f!uA:f!uA:f!uA:f!uA:f!uA:f!uA:f!uA7f!uA9!|}>hQ3Ifm!|}<i!|}Em!|}/jO2S53!|}@k!|}Qk!|}34!v#/3VQ!s72!|}'53!|}/5O1S56!sO0\Q!s72!|}+5!|}Di!|}?!s|1f!s7%!|}5j!|}]h!zJ:i!zJ:i!zJ:i!zJ:i!zJ:i!zJ:i!zJ7i!zJ:!s_/j!u#:j!u#:j!u#:j!u#:j!u#:j!u#7j!u#7!|I>lQ3Ifq!|I<m!|IEq!|I/nO2S57!|I@o!|IQo!|I38!zX0VQ!s72!|I+7!|I/9O1S5:!sO0\Q!s72!|I+9!|IDm!|I?!s|1f!s7%!|I5n!|I]l!z0:m!z0:m!z0:m!z0:m!z0:m!z07m!z08!s]/n!te:n!te:n!te:n!te:n!te7n!te5!{m>pQ3Ifu!{m<q!{mEu!{m/rO2S5;!{m@s!{mQs!{m3<!y|0VQ!s72!{m+;!{m/=O1S5>!sO0\Q!s72!{m+=!{mDq!{m?!s|1f!s7%!{m5r!{m]p!yn:q!yn:q!yn:q!yn:q!yn7q!yn6!s[/r!tK:r!tK:r!tK:r!tK7r!tK3!{9>tQ3Ify!{9<u!{9Ey!{9/vO2S5?!{9@w!{9Qw!{93@O!{92!s71!{9+?!{9/AO1S5BO!{92!s71!{9+A!{9Du!{9?!s|1f!s7%!{95v!{9]t!yT:u!yT:u!yT:u!yT7u!yT4!sY/v!t1:v!t1:v!t17v!t11!z]>xQ3If}!z]<y!z]E}!z]/zO2S5C!z]@{!z]Q{!z]3D!z]3D!z]9!$x@,S5EO1S5F!z]3F!z]9E!z]Dy!z]?F!z]3F!z]8z!z]]x!y::y!y::y!y:7y!y:2!sW/z!so:z!so7z!so/!z%>|Q3Ip+01B!z+<}!z+D!sf%!z/-~O2S5G!z/?p+01@!z2P!sX%!z52H!z53H!z59G!z5/IO1S5J!z53J!z59I!z5D}!z5?J!z53J!z58~!z5]|!y+:}!y+7}!y+0!sU/~!sU7~!sU,!yY=p+01A!y\&F!y\;!y9&!y_FF!y_-p+01CO2S5K!ybCD!ybTD!yb3L!yb3L!yb9K!yb/MO1S5N!yb3N!yb9M!ybC!vD2!ye5N!ye3N!ye7!vU$!yh\!x>%!x|5!tk%!y#+g01C9!vg$!u#,g01C[S5O!sZ$2!sC13!xt&!sU-O2!s:&!#8&,Q39Q!sg/F!sg/!zA?H!zA&!$g38f!z1?M!z12JO2S5P!z1CKO3S5Q!z4R!$g525R!z43R!z49P!z4/SO1S5T!z43T!z49S!z4G!$g8>!t#2f!s7%!z48!$g;R1!xW,!#7I+3S5Ug01D>S5Vg01D_S5Wg01EgS5XQ1Op+01Lg01FmS5Y!s`$g01H1S5ZQ!%2k$12!w5$!s1&+01J!s<+P0!s<,I!s1,H!s1%!xS6JO3S5[Q2lQ1!v7$!s$,g01HNS5\!s0$IUS5]g01JXS5^O4S5_O3S5`g01K\S5aQ3kg01LdS5bg01MVS5cQ5cg01N^S5d!yz$!s%j3vO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5!t$$wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O1Q!uF%5}O1S5~!zm$60g01OfS6!#oL+1S62O2S63Q61!$w6$64O4S65Q3iQ5WQ!vQ$Q5bQ!vG$!sz'~O1S66!t2+66O1S6!{y%68Q!sx%9Q!sp%:!sp%g01PnQ60Q1l!v@$t!sd+1sQ67O1S6;O1S6<O1S6=O4S6>!tQ/g01R6S6?g01RhQ2^g01T0Q2I!tc&!sb%@Q61!$u`'1O!tU$AO2S6B!uT$lO1O4S6CQ2lQ5W!{F$6DO3S6EO3S6F!%<-~!%<-2p-!%1#$!%<14!%:F83|f!s1'41!%9'16O2S6G!%9}0S6H!%:$,!%9j$!%:z73}!s_3I!s,%J!%9]B4<!%3~C!%:#\!%Tv&S6Kg01U8S6L!s[7f9O6S6MO7S6N!%8io_!yU$!tR'O!t&C!%:7m4P!tG-P!%8%lB!s}-Q!uFD9!%8CI!%Z~$hO2S6RQ2~g01U\S6SQ12Q!s+%31Q35O3S6T!sS'!#<''6UO3S6V!%>q&8O8S6W!%9%P!s+$M!s+$N!s+$O!s+$P!s+$Qi2R4__p!%YT$R!}%<!%8F$0O2S6XQ1!%8w&2O2f8O2S6Y!s7&!s3$ZQ!s%%!sZ%!s9$[Q6[!sI$h!#?H$f7!s>%\!ua/]O!%a$06^!s5/!s+8!%9LI!s+$Rf0Q1fp+01]Q1oO2!%9]F!sT$!#AE'Ep+01P!%9lR!%9<$!%9l~!%9l3Q1eg01V?S6_Q5_Q64O2S6`Q!s4&3O2O2eQ!#@,+!s<$5O4eS6aQ5VQ5WQ5`Q6:Q6E!#8>~!#8>LiQ2mQ3n!%LI&!%LR1rO2Q3xO3S6bO3S6cQ!%LE16d!#8}'!#7XD!#5zD!#5@f!#4cD!#90,!~Oq!~GCdQ3=f7O2S6e!~3&!s3$fQ!s%%!~3%!yg$gQ!}X|\Q1Q!}XM\!#Lz'O!}SIP!}Y~!}YMQ!}I,9!}I8:!}I$h!}I->Q6Dg01WCS6!#Iy$!#Nj+JO2S6j!{w$AQ10Q1?O1S6kQ6k!#L|&>Q6kO1S6lg01WaS6m!t;&NQ1Zf1O1!#EI&O4g01XaQ6k!#8?$n!#S]%2g01YCS6of0!#Pq7LO3S6pO3O2i2S2bs!z$$SO2i2T1z!s3$Tg01Z@!uZ'!#Lf$1oQ1vQ3aQ6j!s7$O2S6qQ6jQ5[fz!%ZM~!%ZM<!#3A%!#E;2pf1Q3|!%VZ[6K!%qiA5Q34Q!%Pc'!%Uu-!#DRZg01[KS6rQ12Q6TQ31O3S6s!t/&!sfA6s!t\2!#4&N!vi,3>!#>l'Q3aQ1[!%q>$f1O2S6tO2Q1fQ6tf3!#Sn$!#3:8f0Q1o!#<x0PO!tJ%!}i~!}i5S6ufyQ6qQ6uO2!zX~!zX;!zU4r!zH,!x9@Tg01[nS6v!#EF+6sO3!xv'!xEF!x?'R!s+$[!%vf$S6w!s2$!}s$w!%V$$O3!x-/f0!w},O!%r|$!wx~!wx5g01\US6x!u5'vQ1vp+01JQ6qQ38!s=%!z5%Q1v!xC~!xCu31Q6vQ!~9&!xD%5!~?$Q35!xI\!x:%!}[$0O2S6y!#^_'!xA/!};']!xA~!xA<O8O=Q1[Q6jQ1lO2g01]2S6zQ6jO1O6Q3AQ!#;:-6lQ!#;,'!#df%Q6_Q!#_p$HQ!#_k<K!#_k7J!#_v3Q5Q!#_U6Q5\O3Q5]Q5^O4S6{Q60O!&'j$!#<U-Q!#<I+Q!#<D%6_Q6{Q6=O2O3!#bX%S!#>X5>O4eS6|!#>X,!#ZO'Q!#>X'!uY$!%Qj'S6}!}y,2>f0Q2`!tb%3S6~!#=5$!sb&!sP-f0!sH%7!&1a$T!#J-~!#J-9!|04oQ1!#97$71!#<yC!|QFU!#UI&72!#ZKv6UQ2~!%fr,73Q!#ZF93O6S74O7S75!#VXH!#7t'!#V4$!%WE+3S76Q6vQ2}!tD+7!#J\I!#J8'!xl'!#i]'78!#=a&!s9%f1O!&5s$79!#8g+!tT-!yO&:!#J/9!#Ic+[!&;M$+01[fCp+01QO4S7!#3J$!#Hb~!#Hb42>Q6}!{~$S7<g01]S!s6%!#8f~!#8f6!{Y3!{OF!zX97!&85CQ34g01^6S7=!yi$RQ15Q1iO1!#9;'S7>O7S7?!#EedQ76!#ERG76Q34Q!t_,<O3S7@!#E`K!zI$!zh00O2S7A!&R#%kO2S7BO2S7C!#Er+1[f!#j4+2S7D!#Eq$7D!x|$!#Er0!#@d$[!zh%2S7!yl%!#;L~!#;L43S7FO6g01^YS7GQ2IQ6}O2S7Hg01_aS7I!zw$!zt~!zth!ykc!#5M'6!s%gyO!&6+47J!s;5!sE/KO1S7LO2!{DT!#fg'!si%M!#hH'!{FES7N!sn$!z}'7LQ!zn-!sq$!zn0S7OQ!zc~!zc=2S7PO6!#@o&!#X8$BO!s1+!#st%2O3S7Q!#@q3CO4eg01`m!#@p$O2S7RO6!s$%g01aNS7S!sW/!#u^$65Q6FO3O4S7TeQ7Tg01bUS7U!sk$!t/'MQ6{O3S7V!s['C!s/'!#vM&!#w7&Q65!#u_+O3O3S7WO3S7Xf0O4Q!tO+MQ6{Q7XO4S7YeQ7Yg01ccS7Z!$#W%!$#T$IQ3RO2S7[!$'F'!#Gm$LO2O1S7\!$$E-!sX+UO2S7]Q7\O3S7^!sG6WO2S7_!$+A1KO2S7`O1S7aO3S7b!s^6[O2S7cQ!sG%d!sG6]O2S7!$xm%Q7`!$&P0S7f!sY6_O2S7gQ1Zp+01J!sN%h!sN54!u}$iQ4SO3S7jQ26O2S7kO2S7lO2S7mO2S7nO2S7o!#>U$FQ7ZQ7^Q7op+01E!s4$bQ7np+01D!s4$dQ7mp+01C!s4$fQ7lp+01B!s4$hQ7kp+01A!s4$jQ26fKQ1X!&3O$!s$'!tt,!wf%!#JC'I!#JC=L!#JC7K!#JN3Q6p!#JCD7pQ60!xy%!%E;/7]Q!s72_!to&7pQ68!sX%r!sG0cQ!s72e!sX-9!$/Z2!wx$!sD'@!sD4i!sD-4!sD&26!$/H0S7seQ7seg01d>Q7pp!#M7'1!#am$eFS7tO2S7ug01fNS7vQ12Q7tQ1WQ60O4Q3iQ7uQ!s=,^!s=9aQ68!s=6b!s=9cQ69!s=6!{/%Q6@!sB54QQ64O4Q2lQ7u!wt1O3S7wO3S7xeS7yQ7xQ7Z!#>~'!#c@&7zQ1f!y<%2EO2S7{!$?_%!sN'+01MO2S7|!#Fz%M!sN&}O2S7~!sQ0,2P0O2S80!sy%P0!sQ%81O2S8!s|4LO2S83!s|&LQ2KO2S84O2S85!sQ3!sA$6!sQ&K!#AG$87O2S88!sQ/!#f`5MO3S89O2S8:Q1fQ89Q1zO2S8;O2S8<!~#%8=O2S8>O2S8?O2S8@O2!}/$zQ7{p,3HW0!#?~0!#?x-!#@2$!&Az~!&Az$!#sZ5pQ12Q5eO2S8AQ6cO3!#sL28B!$,K:8!$+e18!&?|58O2S8C!&?|/8!&@aE40f4!sY1!s=$6G!sd/S8D!&@Mi!&?hI0!uo$DO2S8EO!#h|4!#ukZ!&>QD!&=ta!#S6'8EO3!#K%05Q2B!xU%F!#CK&!$+,M!sH:!&=lI31Q34Q!tG+O8O8S8G!$'kpU4__x8!s4$UQ!{z;1d!#x0$f7!#kW$Q!#xD/[f4f7O2Q2EO!$+>&7O2S8HQ8H!s[$Q!&p\2!#xkoUS8I!#N8$`!#xf=Q1o!#xi+!#B@&S!#xdHW1!#xd~!#xdGO4Q7ZQ7~Q8@!s/$|Q7}!#_Y~!#_YI!#V~[33Q74!|Z-33!#\sHS8J!#\v&dQ1wf1O2Q3=!#\24S8K!#\5'`Q1!#D^%`!xc$O!t+%!#\0~!#\05!#:y~!#:y0!$'I<2Q!#:KE!#9?&5!#9V53}!#9V0LO4S8M!#:B33~!sM/!$As'!#;N28C!st1NO4S8O!#:EG!#\AA34Q!#9x'!#f:Y!#eb9:O6S8P!#7^F!$?8%5O2S8Q!#;TK!$2c~!$2c+!#;TE8EQ8Q!#;T$!#;A4!#9|-!$3BkU!~A%!z}?!#9T$!$`C$f9!&q4$5O2O!&yo%f9O2S8RQ!s%%!#::$8!s;%S!#:=$!$>o%ff8!#:3T!#:9U!#4;$f0!#H2+`!$4+?Q1o!#:;$!$44-`p+01H!#:N]!#4b$!#:N~!#:N982Q8?!s/$0Q81!#bU~!#bUh!$;b,!#:/D!|9$X!#9t1f!&Sx&3HP0!#{M~!#{M:!#MZ~!#MZK!#M%N8L!#LS>!#9=-8Q!#L>&!si04!#9D&N!#MP2!&f+~!&f+$3FO2S8T!#f]G8T!$Ow,\O2S8U!#M:~!#M:|U!#8dF!#8bjQ!#IS&_!#65?Q!#IS-!#cr$R!$C9I!#IS~!#ISN85Q8>!s/$3Q84!#6'~!#6'38JQ!#GV,_Q1Q!#GV$_!vf$!#GV~!#GVH!$P,~!$P,=!$OF,!#4K43~f3!#4K,7Q!$a'/!#4K&2Q!$`a$!$CaZM!#E@L19O2S8V!#E@~!#E@r8V!#Yc21:!#Yc$W!#Yc~!#Yc>W!#Yc,O!$R|~!$R|2f7!'8v$!#YW3f7!#f3%XQ!#YI$8X!#F/{!#F%/_!#F%AQ!#E|/_!#6rMON!#6r~!#6rN8Q8=!s/$6Q87!#YG~!#YGk!$7j,!#Y'J!#Y$+7A!#Y$;!#8M'^!$64'^p+01T!#8M~!#8M~!#8MQ!$5ql4Q7>!#4h,7>!wlRf1Q7BO2Q1ff1!'O/26!}]0!#t_$!wq$!wx~!wxH!|^&<Q26!s/$:Q8;fvfuO4!#|A1!#sP-g01fnS8Y!#|A%J!#|A=M!#|A7L!#|L3Q89!#|AD8ZQ5}O2S8[!#i$$8[Q2EO2!#w90Q8YQ8ZQ5~O2S8\!sO&\!sO=66O2S8]!sO&]!sO>7O2S8^!sO&^Q!%+K$!sO7;O2S8_!sO&_Q!'ha,!sO2<O2S8`!sO&`!'F=&!#||0S8aeQ8aeg01h2Q8Z!#|u&3Q1!sD$bQ7v!s4%Q5}Q2E!#{K$!s=0~!s=866!s=97Q2K!s=6;Q1k!s=6<Q1zO4S8cQ2lQ8bO1S8d!#|S/8eO2S8feS8gQ8fQ1XQ26eQ26eg01i;!yY&K!yY>N!yY8M!yd4!#z~5NO3!ylDQ8dO2S8heS8iQ8hQ7Zg01jDS8j!$2'%Q!tr&L!tr>O!tr8N!t}4!tr6O!trFS8kQ7vg01kLS8l!'BU$lRS8m!%+J&!$Hc'8nQ3kO4S8oO4S8pQ1dQ!u?-!sm$Q!sh$Q8mQ68!sc2q!sc&rO4S8s!sc?qQ3:O4S8tO4S8u!#~h%vO2Q!$hV3OO2S8w!#5y$Q1w!{g$!%8c/PO!${#,!$B='012TQ7Z!|>'w!#ab%[Q8w!sT2!$tA~!$tAL{!$sZM!%+4D!$s|~!$s|N!%%+m}Q2~Q6!#Yj&S8xO8O8S8y!#H|~!#H|16XQ6YQ!%#v'!%#l+lQ6\!%#S18z!#Hptfp+01b!%#SOb!|5+Jp+01U!%#S~!%#Sj!}F~!}FL!#U]<3|f2Q!#uS/3~f8Q8OO4S8{!#UI[!#scC5Q34Q!#sX~!#sXz31!#sX=!#3>~!tR%VQ2~Q!$UD'S8|!#3>$}O!#tv~!#tv:df8!#tl$4O2S8~O2Q!%4L/[f4f8!$/y%S90!#3h+6]Q!'qH2!#3eo!#t`%S91!#U`-bO2!$0%J!#3q/U!#t^X!#3<$!#L,~!#L,6!#>Q%lO2Q6zQ8wO1O6!#H7+!$lN$8kQ60O2S9!$k:%!#?2&9!#?`4eg01mXS93Q8kQ8nO2eQ39p-0g01n]S94!#A7&oO3g01o:S95!#AX,g020>S96!sL-S97O4Q!sv%97O2!%T2,101eQ8peQ7ZQ8sQ8v!#At-!#j+$NO2S9!$tG$!#At2!%-`%O2S99!u=4S9:!{5$!#Az,98O2S9;!uq'8!sZ2S9<!#f<~!#f<V!%6\~!%6\{!#@`~!#@`4e!#bQ+6gQ!#@C{a!%6>Oa!z\+T!%6>~!%6>oS9=!#@G~!#@Ge!#|K'3!$6b58D!#}&-8{O4S9>!#@Y~Q!#nq'S9?!#@\~!#@\uV!#@\1S9@!}u,!#??{Q!#=30aO!#kmN!|aU!#=3~!#=3HS9A!#=6$98!+,e$9BQ6zQ98O1S9C!#=<88O2S9D!sU&E!#=?+D!#;$5Fe!#<E%8q!#=='Q!#=8+rO3Q!#=3/Q!#=-+rO3S9G!#=-+G!#=-5s!#=-$uQ26!#=-%!#<w'9:!u2-!%Q#'9HQ!'uj%20[S9I!tI&RQ1Zf0O1g021[Q3!&[t'!%+,%S9JO4Q3:!%{9$!yA$!#=K$dQ9;Q9<!#ap$!t&'Q!s}+QQ1Z!vj$!%+n,3:O3S9K!%4#~!%4#;!s%5!$YI8fO2S9LQ6b!$YI&!sM28A!%NL0s!%NL%!$Yx3O3!#5}'!#5A[6KQ!#4l~!#4lP!#44,!#?MD!t4;!#N7O!#8N9xQ8|!#|92!$29m!yF;1dQ3=Q!#Ml090!$D'%5O!$D5&9O2S9MQ9M!#jm,S!#aU+S!#b'5!#N4M!#N:Uf0!#7o~!#7o$!#AX2!#7u~!#7u9Q7ZQ9HQ9K!#3c~!#3c3!%7T3!#A1$!~N,!#bSE!$<_&!{$;Q9Hf!+9D$!vo~!vo5g022;!#7t'98!%qY'9=Q9Ag023Jg0245S9N!sA+!#8:&!{U%!#9?&!#9y+Og024OS9P!#qV%9Ng0254S9QQ1eg025T!sq,!sd&!%F6%!sj,R!sI49RO<!xd~!xdr!%;h$!xdFO!xd~!xd<O4Q1!+\`%Q99Q!+\O/Q99Q9Q!xS+1S9S!#xS$p+01@f1g026!#Am'!#UZ+PO2S9TQ!+]L$!x1$UO2S9VQ1fQ9U!s~$TQ9SO2S9WO2S9X!#?:%!sG1!xp+!#B<$Yg026]Q9VQ9X!sQ42f!%CF$!%zr-9ZO2S9[O2g027FS9\Q9VO1Q9P!#8,&f!s^0f!s=&9\!#_8$0O2O1i2V1y!sH$V!sN&9UQ9U!zb&9UO2Q9WQ9[g027d!#996[!t20!s19[!sS&!s{$g028J!s7%g028mQ6yO4O2i2W1m!sW$Wi2X1n!s1$X!vf$T!t\'TO2Q9SQ9Zg029Q!}#&!uK&Q!x6$!tN93!sg'Qf0O1!#Cz%1!}'8OBO<O6f0O4Q9Y!#C[~!#C[K1!#C77y!#CS99L!%k&,!#CKA!#RJ4!$B209!s6'oQ12f9O2f9!$O^-!s4/f!sh16G!sC05!#lf&}!sh1!#m%03!tM:8C!s\3!$P~x!%wq+!#V$$6Q4X!#7F$]O3S9^!%}I/!#T_F!sw%9^Q6U!%Bj'!$dU[!#<eE9]!tkH9]Q!%c,:!#VI~!#VI_!%}{/V!%<Y'!#HkN!vuV31!xbZ31Q4:!xb-!#INxi2Y4__x9!s4$YQ!#3G=!#:_&f0f8O2S9_f1O!$;>&[Q9_!#:%0Q1d!$fU$f9!$GL%!$fi'!#I},!%~@$!$fa$1[f7f9!#<$%!#Im{!s+$Y!$WL$d!+8rHQ!#=:%EO!$2I$!%QU$W!#}kR!#Is~!#Is9i2Z3Hx!#Ae$ZO2i2[2Hx!xX$[!#:]$O8O4O4Q9BQ!#Zy&9F!#W_>EO1Q!#XH/e!#ZK18qO4!#Zs4t!#Zs=tO3S9`!#Zs+`!#Zs5ue!$?~'g02:6!sp/!$;_$!ss$O2S9aQ8oQ3iQ9aQ8r!s/'tQ2lQ9a!$6j&S9bO4S9ceS9dQ9cg02;?S9ep,2fxQ1Og02<KS9fQ5!t+$39Q3!s/72!tA$!sy+g!tX$>Q7tO1g02=TQ6=O1Q2l!s;'O1O3S9hQ7wQ8eQ9bp!$A_/!$9N-PQ!$9N6OQ!$9Y2!$9N5P!$9N8S9iQ5\!$9O$Q3HQ1TQ1<!s/$!,'3$<Q3HO2dO3S9jp+01RQ3Jg02>YS9kQ61Q3LO1S9lQ3iQ7tQ5d!#A&$!s4%6A!s=,3q!s=+5dQ3r!s40s!s4,cQ68Q64!#?a$7tQ63!s/'9!sW,5e!t2,!s=/g!s|/5h!s40i!sY9k!sK0l!s40m!s40n!sg,4!s=-p!sK0!u\05r!tB9t!sK0u!s40v!s40w!s40x!s40y!t',3!s=-{!sK0|!z#%!y|$3!s$aS9mQ3ig02?bS9ng02@h!$>p&!#Fh%6=!%AQ$9n!{8%oQ1sQ6<O1S9pQ!$E[2!&[o$6!s%~16!%SC$9q!%TR>!s$ES9rO1S9sO!$Gp6!s=766!s=97Q1UQ!t\$!$Gu7UQ7J!sB-8c!sK31!%Es$6Q9r!tf%t!so5!#Vr'!sB63q!s=9r!s=9s!s=9t!s=9u!s=9v!s=85e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9!wd95!wd95!wd95!wd95!wd95!wd:w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!$P;0!s$cS9u!t7$lQ8n!s/'q!s/,2lQ8l!#4Y$v!sU%wQ2l!#>s%8!#r+%xQ9vQ!#?1$!s%%7tQ12O2S9yQ13O2S9zQ7tO2S9{Q7vQ!s4$!s/$yQ13Q7v!sV%!$NW$O4!%x'-!#6+&{!tQ%|O9S9}Q7XQ38Q11g02AnS9~Q10!%\N$2S:0!t#$!s9+Q!sU$O4S:1O2Q1RQ:0g02C7S:2Q1OQ!#@6%:Q9gQ9hg02D8Q3H!#?L$g02EDQ12Q9iO2Q9bO5S:3Q!%]a&8Q:1O3dQ3;g02EdS:4Q14!&7<$4!&7p$!%UU$4f2O1f1f0!%zE'1{f3f2O!s/&!%`K$:5!#H_$!sI,2!#J?${f2f0O2!sc&4f3O1!sA$!&^p%S:6Q:5!sB&4O1!t$$!sB&g02FBf2!tJ%f0n20!#DH&12!s-%0i2\2b!#Z'$\i2]2b!&KJ$]!s+$XS:7Q!uM4:!#JM$\!s+$]!s+$XS:8f0Q1<Q3IQ1ZQ3HO1S:9!#[9%3HO!&-t'{!sK%O!s1':9O2O3dO4i2^1!#HK$^S::f4f3!u/&L!&fB-g02FfS:!$XP&N!$V\=QQ!#D46PQ!#D?2!#D45Q!$V\F:<g02GkS:=Q9}O1S:>!xP%dQ!+rE&Q!+r@$2HoS:?g02J7Q7wg02K?O2S:@Q:>O2O2Q3kO3S:A!%[q%!&dF'P!y/'B!x;%i2_1r!w4$_!v#%LBS:C!#IA%SQ:<Q9}O4!&i[4NQ!#Ej$SQ3JO5S:D!&i^,!%]'$!u@$MFS:E!u@&FO2O1g02NHS:GQ:<!se$g02OOS:H!sJ&I!&i:'O!&ev/!&k8/!wo+O!wo>R!wo8Q!wz4!wo6R!woHJQ!wb0!w15Q!w1'K!#Rs,_!u7$!w#'TQ:J!w#:O!&m\%T!w#&L!w#5JQ!vr%Q:GQ:J!sv&!v`9!&np@P!t:&!+:g$S:M!&ns-M!&nZ%U!%i?1RO2S:NO!&nZA!+:M%S:O!&nZM!+:S2:P!%c}-3VQ!s72!&nZ&:N!#q2,:QO1S:!&o'0\Q!s72!&nZ&:!+:1<!&nZ,!+:V>!t#2f!s7%!&nZ7!+:YGS:SO!&uk/!{a1Q!{a>T!{a8S!|&4!wu6T!{aHT!{aCS!{a'U!{a<VQ:T!{a:Q!zM&V!zM&V!{a5T!{a/T!sv&!{a3!vO0R!vO>U!vO8T!vZ4!vO6U!vOHWQ:>f1!vO51S!#=@$!vU&T!vU'X!vU<WQ:W!vU:R!vU&W!vU&Y!vU+1!vU'W!vU/W!sv&!vU1!#30@T!t2&!+9p$S:Z!#306Y!#301VO2S:[!#30BWO3S:\!uv%]!#33M!+9_2:^!#332^!#338[!#33-_O1S:`!#332`!#338_!#33F!+9b>!t#2f!s7%!#337!+9eGS:a!#33/!{\+T!{\>W!{\8V!{}4Q:\!{IFbQ:>f3!{I86!{I-W!{I'c!{I<Z!u2&U!u2>X!u28W!u=4!y~6X!}hHd!|s:U!{g&Z!{g&e!{g+4!|s'd!|s/d!sS%!|s3!vC57!vC-X!vC'f!vC<[!vC&V!vC>Y!vC8X!vN4!vC6Y!vCHg!vC:V!vC&[!vC&h!vC+5!vC'g!vC/g!sS%!vC0!#46@X!t0&!#3/$S:i!#466]!#461ZO2S:j!#46B!+:G%S:k!#43M!+:M2:l!#432l!#438!+Sm-:mO1S:n!#432n!#438m!#43F!+:P>!t#2f!s7%!#437Zf!tn$o!#46Dp!#46/!{J29!{J$:oO3S:q!{A<^!{A&Y!{A>\!{A8[!s1,Z!{A<\!{AHr!{A:Y!z7&^!z7&s!z7+8!{A'r!{A/r!sS%!{A1!ud/!&-K&Z!ud>]!ud8\!uo4!ud6]!udHt!ud:Z!ud&_!ud&u!ud+9!ud't!ud/t!sS%!ud-!}}A\!t-&!+9u$S:v!}}7a!}}2^O2S:w!}}C_O3S:x!~$%y!~$N!+9d2:z!~$3z!~$9!%%B,S:{O1S:|!~$3|!~$9{!~$G!+9g>!t#2f!s7%!~$8!+9jGS:}!#?50!zk'a!zk&\!zk>_!zk8^!{44Q:x!zXF~!zX:]!yP&b!yP%;0!yP+<Q!&82-]!tx>`!tx8_!u'4!yt6`!|eG;1!|&-;!s^$b!|&1!uL3^!uL&c!uL&2!uL+=!xx$LO1S;3!{~&c!z{/!|%%!&[<%2!|'CaO3S;4!|'$;5!t\&S;6!$;^'!tg%!tM3!vs+^!vs>a!vs8`!v~4Q;4!v`F7Q9l!v`+7!ul%9oO3S;8!vc<_!vc&d!vc&9!u<+>Q!v[+d!v[5aO2S;:!$^-$;;!vaCbO3O2S;<O3S;=!tZ&!|d%ef0O1Q;6g02PRS;>!uc$;!vN$!ty3`!ty&!+=>$S;?!ty+?!ty,e!$]K%!t^A!+<l%S;@!t[+012Tf0Q;:Q6zQ;:O1S;AO6!xK'!v5=;:O1Q!uP%B!w+':7Q!#ec'M!sV$!#e[$L!#e[2M!#e[';3!#e[%!#eV$!#>E&!$$s$L!$$s,LO2dO3Q;3O3Q6iQ1=Q;3Q1=!vM5b!vM&g!vM&C!u9+Af!'Lq&g!#8|1dO2S;D!v\CeO3S;E!v_%!'UQ$O3i2`1b!vd$`S;Gf1Q3Mf0!v^+!te-a!te&f!te&H!te+@!#:d+f!tf2c!}\Ed!xA'I!t`&g02PnS;J!#<@=c!tZ&h!tZ&K!#<@6h!tZ2eO2S;L!t]Cf!t]'M!#<=Mf!#<=1;!'UO0VQ!s72!#<=&;L!#<=,;OO1S;!#a&0\Q!s72!#<=&;!,a0-;Q!#<@<!,8l,S;R!#<C3!t,2f!s7%!#<C7e!#<CG;!#`_'fAQ7Z!}>'!{'-!|i$F!v|/!,J/\AO<S;T!u7,1SfAQ3RO2!wj5e!wj3UO3S;V!sb3UO2Q!sA%W!sA3W!s}+;!$m4,S;XO1S;YO3S;Z!sY3[O2Q!sA%[!sA3]!st,X!#A+0S;\!sS3_!sS%!xA%c!sU3]!sU3c!tE+^!sA3e!sA+_!xU01SfC!#TK,d!x[5S;`O2S;aO2S;bO2S;cO2S;dO2S;!|i$fO2S;gO2S;hO2S;if0Q7ZQ;TQ;hg02QH!xS[p+01bfAQ3jQ3;p+01Lf9O!yr$;VQ;gg02RWS;j!xm-Q3geS;kO2S;l!#=i/b!#=i=e!#=i7d!s1,c!#=i&E!#=iEmg02S5S;nQ9mQ;k!|'$1Q;Uf=Q;kO!$^B$=Q;UO2S;o!&\Q%=Q;l!z:$!#8n&N!uJ$RQ1=!#g:$!{71!+F61!#;R%`S;p!t+'NO2S;qQ1SfB!{{$f0O6i2a1!$Bq$a!va$WQ;fQ!v\/U!v\%rO2S;s!v\&;mQ!u@&r!u@0rO1Q!u5/s!u52;pQ!tN+U!tN%!tI-ZQ;e!tI0W!tI%tO2S;u!tI4t!tI'Yf=Q;t!vc,YO2S;v!tT,u!{G$!tT'P!vc:!#8c$!#7`/S;w!vf/x!t/'PO2S;y!u>&W!u>4[Q;d!u>0[!u>%zO2S;{!u>4z!u>0zO1Q!u3/{!u32;xQ!tI+[!tI4\Q;c!tI0]!tI%|O2S;}!tI4|!tI&!#4t+h!#5b$~f=Q;|!vq,~O2!ta,}Q;~!ta+!#:W+hO2S<0O1!v~5;w!zW7Q!'-E%!sj%ZQ<0Q;Q!$g3&!%gO%Q1ZO2S<1!$\h~!$\h9!'3c[!'Q~$TQ6RO3Q!'3i'6V!$XE-!$RQF!tV&1!&z$%Q6w!w&$!zo%!s4$!vr'!v|-!'3t428!{C$!&22~!&22:O8!zg&]!zg4]Q;b!zg0_!zg$<2O2S<3!zg3<2!zg,!&r{$!&t\$c!&~a,2O1S<4f=Q<2!zv+<4!zv-<3Q<4!zv/!sp/d!&v&,<5O2S<6!{04!#<\$!+T8,S<7!{5>6Q;RQ<!'-=&<5!x;+f0Q<7!#Kq&!&9S~!&9SR!{=?!'&^$!'6]$31!{2M!{%/f0!'&',3af0!zw5!zq%7O!-/q$!$yU~!$yU4<6Q7IQ<5!wY~!wY57NQ7O!ul&p+01m!}_~!}_=2O6!}c+_!}c4^Q;a!}c0c!}c%8O2S<9!}c48!#:o-<8!#:o0<9!#:o=c!tI4_Q;`!tI0e!tI%:O2S<;!tI4:!tI0:!tI2;!tI>e!tI03gQ3lf;f1g02T9f1Q3j!#EF$f0O5O2i2b2Hr!{G$bi2c2r!#\1$c!%sv-!s$%S<<O4O4i2d3Hms!t+$d!s+$^!s2%i2e4__rc!s4$e!sl$di2f4Hinv!s4$!$tH%n211100001012!s/$0!tB%^i2g3Hf!t[%g!sSEh2H!-+Z$h!sRC!s+$L!sL'0!sL-!sO%i2i1e!u-$ii2j4Hsok!s4$ji2k3Hfb!s3$ki2l3Hv!s3%li2m5Hpin!v#%mi2n4Hsc!$`c$ni2o3Hs!v$%oi2p2K!$A6$p!$A#$}Q5UO1!'=w,!'ss&!&zy+!'rZ-:Q6?Q!'qy/<=!$D]'3S<>O3S<?O3S<@Q!'`s1<?Q!'Vb1<>Q!'?B-!sp,!'>^0}Q6~O!u'%!'>x1}Q70!s@+!&#J~!&#Jig02UDS<A!#8_772O6!$n$B!&+\,!sl;7O6O!'<qP78g02UhS<!$Be%Q79Q7:Q!s5'!s+2!&$C'Q!'<%~!'<%;7<Q7FO6Q7HQ!'+c$}Q7QO1!'+E2<=O4eQ!'+8+Q!'+39<@O3O4S<CeQ<CQ!'+-$!''v'<=Q7WO3S<D!''M5<DO4S<EeQ<EQ!&x6$!%zg$!%x|$9dQ9cQ!$gX+Q!$gSA:Q!$gS0<FQ!$g/3!$ex1!$e^+Q!$eY%HO1S<GQ9mQ9oQ9pQ9uQ9wQ!$Qp$9|O9S<HQ<DQ38Q!$PP3!s@$O4S<I!#eZ$:0Q!$PK1!t`%!$P'/<I!$P'$Q!$L<<Q:;Q:<Q:=Q<!tl$J!$J`7Q:?Q:@Q<JO!$JL'<KQ:B!#}m;SQ:<Q<H!#r''!$Ii7Q:E!tD&LO2!#yK%!$I_$Q:H!s@&MO!$IZH:JQ!u20<KQ!$GqB!tm/!$GW7!te-!$GW%!t]:!#{>5!$G=0IQ!$FQ+!$C1::T!u85!$AHA!u8/!$A-7!u8-!$A-%!u84!tL'WQ<J!$?\,<KQ!$??B!tL/!$>}7!tL-!$>}%!tL2!vV7Z!vV2!$=t'!$:T4:bQ<J!$9=,<KQ!$8x?:d!u&0!$747!u&-!$74%!u&3!t:,!$6o>:g!t:0!$5'7!t:-!$5'%!t:0!v<7i!v<2!$3}'!$0Z4<KQ!$0F?:r!tp0!$-Z7!tp-!$-Z%!tp1!$-Z0:t!sx0!$+n7!sx-!$+n%!sx-!uh7v!uh2!$'e'!$$E<:~!tV/!#~l5;1!tV-!#}B&!tV0!s`%!#{Y-:9Q!#|++<N!#|+D;7Q<G!#Hd$!#z]1!#w4/:9Q!#yI7<NQ!#yD4!#y&/:9Q!#xN7!#xF::9Q!#x1,:!#J<%9jQ:9!#J<':9Q!#uT$I!#uT,!#u:0IQ!#tQ'Q!#tL4!#t20IQ!#sF+!#oxFI!#ox,;if0Q!#Je$pB!#J^2!s+$!#JV%!s+$f!#IMGg!sLH!#JAc!tl$i!s+$j!s+$!#J@$l!s+$m!s+$n!s+$o!sp$pf0O1n10212`12_01021112i1112X!sN$`!s+$ci2q3K!#DK%qi2r3K!#D^%r!tZ+0!u$9i2s3K2!-Cf$s!u/7!sS1t3K2!s3%t!sSEu3K1!%3o$u!sSEv3K1!%3p$v!sSEw3K1!'-j$w!sSEx2K!sR%x!sREy3K3!#K]$y!sSEz3K3!s3%z!sSE{3K2!tU%{!sSE|3K2!tU%|!sSE}3K1!|O%}!sSE~3K1!t$%~!sSD303K1!s3$30!sSE12K!tT$31!sR=i323HK'pB2132i333HWB!s3$3i343Hv!th$34i353Hv!tH%5!{$=i361a!se$6i374HdPW!s4$7i382WP!s2$8i393Hwb!s3$9i3:6Hwin_!|z$3:i3;2Hi!t6$;i3<2Hw!s2$<i3=2Hk!s2$=i3>2H!tg%>i3?2H!|h$3?i3@2H!{E$3@i3A3H2!uu%Ai3B3H2!{2$3Bi3C2H!}O$3Ci3D2HM!s2$Di3E2HK!s2$Ei3F4regs!s4$Fi3G1!tI%GpB0120i3H1!tf%Hi3I2ob!s2$I!sC$Wi3J2SV!s8$Jo").
Qed.

Lemma wlegA_loop : forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 6 = zw (WB + w) -> getr regs 29 = zw (WB + w) -> getr regs 22 = zw (P0 + i) -> getr regs 7 = zw (P0 + i) ->
  getr regs 5 = zw (P0 + i + 1) -> getr regs 1 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= WN -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x438)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x46c)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit (is_window s) (FWin w) ob i k)
   /\ getr R 22 = zw (P0 + (i + Z.of_nat k)) /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 9 = zw (P0 + (i + Z.of_nat k))
   /\ getr R 6 = zw (WB + w + Z.of_nat k)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 22; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob w i regs HK HM H6 H29 H22 H7 H5 H1 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (ifp_win_b C) as Hwb. destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  destruct (wtripA SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H6 H29 H22 H7 H5 H1 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A6 & A29 & A22 & A7 & A5 & A1 & A13 & A9 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get (is_window s) w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit fval from_succ]; exact HM1|].
    split; [rewrite A22; f_equal; lia|]. split; [rewrite A13; f_equal; lia|]. split; [rewrite A9; f_equal; lia|].
    split; [rewrite A6; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A6; f_equal; lia) ltac:(rewrite A29; f_equal; lia) ltac:(rewrite A22; f_equal; lia)
                 ltac:(rewrite A7; f_equal; lia) ltac:(rewrite A5; f_equal; lia) ltac:(rewrite A1; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B22 & B13 & B9 & B6 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit fval from_succ]; exact HM2|].
    split; [rewrite B22; f_equal; lia|]. split; [rewrite B13; f_equal; lia|]. split; [rewrite B9; f_equal; lia|].
    split; [rewrite B6; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wlegA : wlegA_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Proof.
  intros SV m f n wi regs HK HM Hfr H6 H29 H22 H7 H5 H1 Hn Hn17 Hwi HwiN Hbeg HoN. cbv zeta.
  destruct (wlegA_loop n SV m (f_ob f) wi (f_out f) regs HK HM H6 H29 H22 H7 H5 H1 Hn Hn17 Hwi HwiN ltac:(lia) HoN)
    as (R & m' & Hms & HK' & HM' & A22 & A13 & A9 & A6 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_ob, Hfr; exact HM'|]. rewrite cpn_out.
  split; [exact A22|]. split; [exact A13|]. split; [exact A9|]. split; [exact A6| exact Hfr'].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition wtripB_stmt (hd : word) : Prop :=
  forall SV m ob w i k regs,
    KR regs -> MEMI SV m ob ->
    getr regs 6 = zw (WB + w) -> getr regs 29 = zw (WB + w) -> getr regs 22 = zw (P0 + i) -> getr regs 13 = zw (P0 + i) -> getr regs 5 = zw k ->
    1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON ->
    exists R, msteps s6u_segs (mkst regs hd m s6u_rom)
                (mkst R (if k =? 1 then ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) else hd) (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6u_rom)
     /\ KR R /\ getr R 6 = zw (WB + w + 1) /\ getr R 29 = zw (WB + w + 1) /\ getr R 22 = zw (P0 + i + 1) /\ getr R 13 = zw (P0 + i + 1)
     /\ getr R 5 = zw (k - 1) /\ getr R 1 = zw (P0 + i + 1)
     /\ (forall q, reg_in q [1; 5; 6; 7; 13; 22; 29]%bv = false -> getr R q = getr regs q).

Local Ltac wtripB_tac R HR Hfr Hms :=
  let HK' := fresh "HK'" in
  intros SV m ob w i k regs HK HM H6 H29 H22 H13 H5 Hk Hw Hi;
  pose proof (MEMI_win C SV m ob HM) as Hwin_m; pose proof (ifp_win_b C) as Hwb;
  pose proof (MEMI_map_P SV m ob HM) as WP; pose proof (ifp_d_PW C) as HdPW;
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1]; assert (HWB : 0 < WB) by (apply HWpos; lia);
  pose proof HK as HK'; kr_destr HK; clear_layout;
  destruct (Z.eqb_spec k 1) as [K1|K1];
  [ lazymatch goal with |- exists R0, msteps _ ?st _ /\ _ =>
      symex s6u_segs fastC6 14%nat [false; false; false] [RVal (EVar 37%nat)]
        [(6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EAdd (EVar 34%nat) (EVar 35%nat));
         (13, EAdd (EVar 34%nat) (EVar 35%nat)); (5, EVar 36%nat); (18, ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 256)] NoRegions
        [WB; w; P0; i; k; arr_get (is_window s) w] NoVals F0 F0' st R HR Hfr Hms end
  | lazymatch goal with |- exists R0, msteps _ ?st _ /\ _ =>
      symex s6u_segs fastC6 14%nat [false; false; true] [RVal (EVar 37%nat)]
        [(6, EAdd (EVar 32%nat) (EVar 33%nat)); (29, EAdd (EVar 32%nat) (EVar 33%nat)); (22, EAdd (EVar 34%nat) (EVar 35%nat));
         (13, EAdd (EVar 34%nat) (EVar 35%nat)); (5, EVar 36%nat); (18, ELit 2)]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 256)] NoRegions
        [WB; w; P0; i; k; arr_get (is_window s) w] NoVals F0 F0' st R HR Hfr Hms end ];
  try side; guards;
  lazymatch goal with
  | |- exists R0, _ =>
      exists R; split; [exact Hms|];
      split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|];
      repeat lazymatch goal with
        | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
        | |- forall q, _ => fr_weak Hfr
        end
  | |- _ => idtac
  end.

Lemma wtripB_22a2c : wtripB_stmt ((waddr! (AddrU.f_inflate_fast + 0x5ac)) : word).
Proof. unfold wtripB_stmt. wtripB_tac R HR Hfr Hms. Qed.
Lemma wtripB_22a98 : wtripB_stmt ((waddr! (AddrU.f_inflate_fast + 0x618)) : word).
Proof. unfold wtripB_stmt. wtripB_tac R HR Hfr Hms. Qed.

Lemma wlegB_loop : forall hd, wtripB_stmt hd -> forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 6 = zw (WB + w) -> getr regs 29 = zw (WB + w) -> getr regs 22 = zw (P0 + i) -> getr regs 13 = zw (P0 + i) -> getr regs 5 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 17 -> 0 <= w -> w + Z.of_nat k <= WN -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps s6u_segs (mkst regs hd m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit (is_window s) (FWin w) ob i k)
   /\ getr R 22 = zw (P0 + (i + Z.of_nat k)) /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 1 = zw (P0 + (i + Z.of_nat k))
   /\ getr R 6 = zw (WB + w + Z.of_nat k)
   /\ (forall q, reg_in q [1; 5; 6; 7; 13; 22; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros hd TRIP. induction k as [|k IH]; intros SV m ob w i regs HK HM H6 H29 H22 H13 H5 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (ifp_win_b C) as Hwb. destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  destruct (TRIP SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H6 H29 H22 H13 H5 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A6 & A29 & A22 & A13 & A5 & A1 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get (is_window s) w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit fval from_succ]; exact HM1|].
    split; [rewrite A22; f_equal; lia|]. split; [rewrite A13; f_equal; lia|]. split; [rewrite A1; f_equal; lia|].
    split; [rewrite A6; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A6; f_equal; lia) ltac:(rewrite A29; f_equal; lia) ltac:(rewrite A22; f_equal; lia)
                 ltac:(rewrite A13; f_equal; lia) ltac:(rewrite A5; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B22 & B13 & B1 & B6 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit fval from_succ]; exact HM2|].
    split; [rewrite B22; f_equal; lia|]. split; [rewrite B13; f_equal; lia|]. split; [rewrite B1; f_equal; lia|].
    split; [rewrite B6; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wlegB_of_loop : forall hd, wtripB_stmt hd ->
  wlegB_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) hd.
Proof.
  intros hd TRIP SV m f n wi regs HK HM Hfr H6 H29 H22 H13 H5 Hn Hn17 Hwi HwiN Hbeg HoN. cbv zeta.
  destruct (wlegB_loop hd TRIP n SV m (f_ob f) wi (f_out f) regs HK HM H6 H29 H22 H13 H5 Hn Hn17 Hwi HwiN ltac:(lia) HoN)
    as (R & m' & Hms & HK' & HM' & A22 & A13 & A1 & A6 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_ob, Hfr; exact HM'|]. rewrite cpn_out.
  split; [exact A22|]. split; [exact A13|]. split; [exact A1|]. split; [exact A6| exact Hfr'].
Qed.
Lemma wlegB_22a2c : wlegB_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrU.f_inflate_fast + 0x5ac)) : word).
Proof. exact (wlegB_of_loop _ wtripB_22a2c). Qed.
Lemma wlegB_22a98 : wlegB_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem) ((waddr! (AddrU.f_inflate_fast + 0x618)) : word).
Proof. exact (wlegB_of_loop _ wtripB_22a98). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma wtrip2 : forall SV m ob w i k regs,
  KR regs -> MEMI SV m ob ->
  getr regs 5 = zw (WB + w) -> getr regs 7 = zw (WB + w) -> getr regs 13 = zw (P0 + i) -> getr regs 9 = zw (P0 + i) -> getr regs 29 = zw k ->
  1 <= k < 2 ^ 31 -> 0 <= w < WN -> 0 <= i < ON ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom)
              (mkst R (if k =? 1 then ((waddr! (AddrU.f_inflate_fast + 0x4ac)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x480)) : word)) (wbytes m (zw (P0 + i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6u_rom)
   /\ KR R /\ getr R 5 = zw (WB + w + 1) /\ getr R 7 = zw (WB + w + 1) /\ getr R 13 = zw (P0 + i + 1) /\ getr R 9 = zw (P0 + i + 1)
   /\ getr R 29 = zw (k - 1) /\ getr R 1 = zw (P0 + i + 1)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob w i k regs HK HM H5 H7 H13 H9 H29 Hk Hw Hi.
  pose proof (MEMI_win C SV m ob HM) as Hwin_m. pose proof (ifp_win_b C) as Hwb.
  pose proof (MEMI_map_P SV m ob HM) as WP. pose proof (ifp_d_PW C) as HdPW.
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1]. assert (HWB : 0 < WB) by (apply HWpos; lia).
  pose proof HK as HK'. kr_destr HK. clear_layout.
  destruct (Z.eqb_spec k 1) as [K1|K1].
  - symex s6u_segs fastC6 14%nat [false; false; false] [RVal (EVar 37%nat)]
      [(5, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (13, EAdd (EVar 34%nat) (EVar 35%nat));
       (9, EAdd (EVar 34%nat) (EVar 35%nat)); (29, EVar 36%nat); (18, ELit 2); (8, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^31); (37%nat, 256)] NoRegions
      [WB; w; P0; i; k; arr_get (is_window s) w] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    repeat lazymatch goal with
      | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
      | |- forall q, _ => fr_weak Hfr
      end.
  - symex s6u_segs fastC6 14%nat [false; false; true] [RVal (EVar 37%nat)]
      [(5, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (13, EAdd (EVar 34%nat) (EVar 35%nat));
       (9, EAdd (EVar 34%nat) (EVar 35%nat)); (29, EVar 36%nat); (18, ELit 2); (8, ELit (-1))]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^31); (37%nat, 256)] NoRegions
      [WB; w; P0; i; k; arr_get (is_window s) w] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    repeat lazymatch goal with
      | |- getr R ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
      | |- forall q, _ => fr_weak Hfr
      end.
Qed.

Lemma wleg2_loop : forall k SV m ob w i regs,
  KR regs -> MEMI SV m ob ->
  getr regs 5 = zw (WB + w) -> getr regs 7 = zw (WB + w) -> getr regs 13 = zw (P0 + i) -> getr regs 9 = zw (P0 + i) -> getr regs 29 = zw (Z.of_nat k) ->
  (1 <= k)%nat -> Z.of_nat k < 2 ^ 31 -> 0 <= w -> w + Z.of_nat k <= WN -> 0 <= i -> i + Z.of_nat k <= ON ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x4ac)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit (is_window s) (FWin w) ob i k)
   /\ getr R 13 = zw (P0 + (i + Z.of_nat k)) /\ getr R 1 = zw (P0 + (i + Z.of_nat k)) /\ getr R 9 = zw (P0 + (i + Z.of_nat k))
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob w i regs HK HM H5 H7 H13 H9 H29 Hk Hk17 Hw Hwk Hi Hik; [lia|].
  pose proof (ifp_win_b C) as Hwb. destruct (Hwb w ltac:(lia)) as [Hv0 Hv1].
  destruct (wtrip2 SV m ob w i (Z.of_nat (Datatypes.S k)) regs HK HM H5 H7 H13 H9 H29 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & HK1 & A5 & A7 & A13 & A9 & A29 & A1 & Hfr1).
  pose proof (MEMI_cp1 C SV m ob i (arr_get (is_window s) w) HM ltac:(lia) ltac:(lia)) as HM1.
  destruct k as [|k'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    exists R1. eexists. split; [exact Hms1|]. split; [exact HK1|].
    split; [cbn [cblit fval from_succ]; exact HM1|].
    split; [rewrite A13; f_equal; lia|]. split; [rewrite A1; f_equal; lia|]. split; [rewrite A9; f_equal; lia| exact Hfr1].
  - replace (Z.of_nat (Datatypes.S (Datatypes.S k')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    destruct (IH SV _ _ (w + 1) (i + 1) R1 HK1 HM1 ltac:(rewrite A5; f_equal; lia) ltac:(rewrite A7; f_equal; lia) ltac:(rewrite A13; f_equal; lia)
                 ltac:(rewrite A9; f_equal; lia) ltac:(rewrite A29; f_equal; lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & m2 & Hms2 & HK2 & HM2 & B13 & B1 & B9 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|]. split; [cbn [cblit fval from_succ]; exact HM2|].
    split; [rewrite B13; f_equal; lia|]. split; [rewrite B1; f_equal; lia|]. split; [rewrite B9; f_equal; lia|]. fr_chain2 Hfr2 Hfr1.
Qed.

Lemma wleg2 : wleg2_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Proof.
  intros SV m f regs HK HM Hfr H5 H7 H13 H9 H29 Hw1 HwN Hbeg HoN. cbv zeta.
  assert (HwnB : x_wnext X < 2 ^ 31) by (pose proof Hwnext1 as B; change (is_wnext s) with (x_wnext X) in B; exact B).
  destruct (wleg2_loop (Z.to_nat (x_wnext X)) SV m (f_ob f) 0 (f_out f) regs HK HM ltac:(rewrite Z.add_0_r; exact H5) ltac:(rewrite Z.add_0_r; exact H7)
              H13 H9 ltac:(rewrite H29; f_equal; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R & m' & Hms & HK' & HM' & A13 & A1 & A9 & Hfr').
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  split; [rewrite cpn_ob, Hfr; exact HM'|]. rewrite cpn_out.
  split; [rewrite A13; f_equal; lia|]. split; [rewrite A1; f_equal; lia|]. split; [rewrite A9; f_equal; lia| exact Hfr'].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma w3_trip : forall SV m ob fr fout len regs,
  KR regs -> MEMI SV m ob ->
  getr regs 29 = zw (faddr WB P0 fr) -> getr regs 5 = zw (faddr WB P0 fr) -> getr regs 1 = zw (P0 + fout) -> getr regs 13 = zw (P0 + fout) ->
  getr regs 27 = zw len ->
  3 <= len < 2 ^ 17 -> 0 <= fout -> fout + 3 <= ON -> srcn_ok WN fout fr 3 ->
  let ob' := cblit (is_window s) fr ob fout 3 in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) m s6u_rom)
                 (mkst R (if 2 <? len - 3 then ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word)) m' s6u_rom)
   /\ KR R /\ MEMI SV m' ob'
   /\ getr R 29 = zw (faddr WB P0 (fr_add fr 3)) /\ getr R 5 = zw (faddr WB P0 (fr_add fr 3))
   /\ getr R 1 = zw (P0 + (fout + 3)) /\ getr R 13 = zw (P0 + (fout + 3)) /\ getr R 27 = zw (len - 3)
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout len regs HK HM H29 H5 H1 H13 H27 Hlen Hfout Hfout3 Hsrc ob'.
  pose proof HK as HK'. kr_destr HK. clear_layout.
  assert (HWB : match fr with FWin _ => 0 < WB | FOut _ => True end) by (destruct fr; [apply HWpos; cbn in Hsrc; lia| exact I]).
  (* [comment removed for export] *)
  pose proof (srcn_src_ok fout fr 3 0 Hsrc ltac:(lia)) as S0. cbn [fr_add Z.of_nat] in S0. rewrite Z.add_0_r in S0.
  pose proof (faddr_range C fout fr S0 ltac:(lia)) as [Fa0 Fa1].
  assert (Fa2 : 1 <= faddr WB P0 fr) by (destruct fr; cbn in S0, HWB |- *; lia).
  pose proof (faddr_disj C fout fr S0 ltac:(lia)) as Fd.
  pose proof (fval_byte C SV m ob fout fr HM S0 ltac:(lia)) as [Fv0 Fv1].
  pose proof (src_read C SV m ob fout fr _ HM S0 ltac:(lia) eq_refl) as RD0.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  symex s6u_segs fastC6 12%nat [false; false; false; false] [RVal (EVar 35%nat)]
    [(29, EVar 32%nat); (5, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (18, ELit 2); (8, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
    [faddr WB P0 fr; P0; fout; fval (is_window s) ob fr] NoVals F0 F0'
    (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) m s6u_rom) R1 HR1 Hfr1 Hms1.
  all: try side. all: guards.
  pose proof (MEMI_cp1 C SV m ob fout _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  clear WP RD0 Fd.
  set (m1 := wbytes m _ _) in Hms1, HM1. set (ob1 := arr_set ob fout _) in HM1.
  symex_reg HR1 (23%bv : reg) as A23. symex_reg HR1 (29%bv : reg) as A29. symex_reg HR1 (6%bv : reg) as A6. symex_reg HR1 (7%bv : reg) as A7.
  symex_reg HR1 (5%bv : reg) as A5. symex_reg HR1 (13%bv : reg) as A13.
  assert (A27 : getr R1 27 = zw len) by (rewrite (Hfr1 27%bv eq_refl); exact H27).
  assert (A18 : getr R1 18 = zw 2) by (rewrite (Hfr1 18%bv eq_refl); exact K18).
  assert (A8 : getr R1 8 = zw (-1)) by (rewrite (Hfr1 8%bv eq_refl); exact K8).
  (* [comment removed for export] *)
  pose proof (srcn_src_ok fout fr 3 1 Hsrc ltac:(lia)) as S1. cbn [fr_add Z.of_nat] in S1. change (Z.of_nat 1) with 1 in S1.
  pose proof (faddr_disj C (fout + 1) (from_succ fr) S1 ltac:(lia)) as Fd. rewrite faddr_succ in Fd.
  pose proof (fval_byte C SV m1 ob1 (fout + 1) (from_succ fr) HM1 S1 ltac:(lia)) as [Fv10 Fv11].
  pose proof (src_read C SV m1 ob1 (fout + 1) (from_succ fr) (faddr WB P0 fr + 1) HM1 S1 ltac:(lia) ltac:(rewrite faddr_succ; reflexivity)) as RD1.
  pose proof (MEMI_map_P SV m1 ob1 HM1) as WP.
  symex s6u_segs fastC6 6%nat [false; false] [RVal (EVar 35%nat)]
    [(23, EVar 32%nat); (29, EAdd (EVar 32%nat) (ELit 1)); (6, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 1)); (7, EAdd (EVar 33%nat) (EVar 34%nat)); (8, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
    [faddr WB P0 fr; P0; fout; fval (is_window s) ob1 (from_succ fr)] NoVals F0 F0'
    (mkst R1 ((waddr! (AddrU.f_inflate_fast + 0x69c)) : word) m1 s6u_rom) R2 HR2 Hfr2 Hms2.
  all: try side. all: guards.
  pose proof (MEMI_cp1 C SV m1 ob1 (fout + 1) _ HM1 ltac:(lia) (conj Fv10 Fv11)) as HM2.
  clear WP RD1 Fd.
  replace (P0 + fout + 1) with (P0 + (fout + 1)) in Hms2 by lia.
  set (m2 := wbytes m1 _ _) in Hms2, HM2. set (ob2 := arr_set ob1 (fout + 1) _) in HM2.
  symex_reg HR2 (29%bv : reg) as B29. symex_reg HR2 (6%bv : reg) as B6.
  assert (B7 : getr R2 7 = zw (P0 + fout)) by (rewrite (Hfr2 7%bv eq_refl); exact A7).
  assert (B5 : getr R2 5 = zw (faddr WB P0 fr)) by (rewrite (Hfr2 5%bv eq_refl); exact A5).
  assert (B13 : getr R2 13 = zw (P0 + fout)) by (rewrite (Hfr2 13%bv eq_refl); exact A13).
  assert (B23 : getr R2 23 = zw (faddr WB P0 fr)) by (rewrite (Hfr2 23%bv eq_refl); exact A23).
  assert (B27 : getr R2 27 = zw len) by (rewrite (Hfr2 27%bv eq_refl); exact A27).
  assert (B18 : getr R2 18 = zw 2) by (rewrite (Hfr2 18%bv eq_refl); exact A18).
  (* [comment removed for export] *)
  pose proof (srcn_src_ok fout fr 3 2 Hsrc ltac:(lia)) as S2. cbn [fr_add Z.of_nat] in S2. change (Z.of_nat 2) with 2 in S2.
  pose proof (faddr_disj C (fout + 2) (from_succ (from_succ fr)) S2 ltac:(lia)) as Fd. rewrite !faddr_succ in Fd.
  pose proof (fval_byte C SV m2 ob2 (fout + 2) (from_succ (from_succ fr)) HM2 S2 ltac:(lia)) as [Fv20 Fv21].
  pose proof (src_read C SV m2 ob2 (fout + 2) (from_succ (from_succ fr)) (faddr WB P0 fr + 2) HM2 S2 ltac:(lia) ltac:(rewrite !faddr_succ; lia)) as RD2.
  pose proof (MEMI_map_P SV m2 ob2 HM2) as WP.
  assert (Eob : ob' = arr_set ob2 (fout + 2) (fval (is_window s) ob2 (from_succ (from_succ fr)))).
  { subst ob' ob2 ob1. cbn [cblit]. f_equal. lia. }
  rewrite Eob. clear Eob.
  destruct (Z.ltb_spec 2 (len - 3)) as [Hc|Hc].
  - symex s6u_segs fastC6 8%nat [true] [RVal (EVar 35%nat)]
      [(29, EAdd (EVar 32%nat) (ELit 2)); (6, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 2)); (7, EAdd (EVar 33%nat) (EVar 34%nat));
       (5, EVar 32%nat); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (23, EVar 32%nat); (27, EVar 36%nat); (18, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^17)] NoRegions
      [faddr WB P0 fr; P0; fout; fval (is_window s) ob2 (from_succ (from_succ fr)); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrU.f_inflate_fast + 0x6b4)) : word) m2 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: guards.
    pose proof (MEMI_cp1 C SV m2 ob2 (fout + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fout + 2) with (P0 + (fout + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (29%bv : reg) as C29. symex_reg HR3 (5%bv : reg) as C5. symex_reg HR3 (1%bv : reg) as C1.
    symex_reg HR3 (13%bv : reg) as C13. symex_reg HR3 (27%bv : reg) as C27.
    split; [rewrite C29; f_equal; rewrite faddr_add; cbn; lia|]. split; [rewrite C5; f_equal; rewrite faddr_add; cbn; lia|].
    split; [rewrite C1; f_equal; lia|]. split; [rewrite C13; f_equal; lia|].
    split; [rewrite C27; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
  - symex s6u_segs fastC6 10%nat [false] [RVal (EVar 35%nat)]
      [(29, EAdd (EVar 32%nat) (ELit 2)); (6, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 2)); (7, EAdd (EVar 33%nat) (EVar 34%nat));
       (5, EVar 32%nat); (13, EAdd (EVar 33%nat) (EVar 34%nat)); (23, EVar 32%nat); (27, EVar 36%nat); (18, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256); (36%nat, 2^17)] NoRegions
      [faddr WB P0 fr; P0; fout; fval (is_window s) ob2 (from_succ (from_succ fr)); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrU.f_inflate_fast + 0x6b4)) : word) m2 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: guards.
    pose proof (MEMI_cp1 C SV m2 ob2 (fout + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fout + 2) with (P0 + (fout + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (29%bv : reg) as C29. symex_reg HR3 (5%bv : reg) as C5. symex_reg HR3 (1%bv : reg) as C1.
    symex_reg HR3 (13%bv : reg) as C13. symex_reg HR3 (27%bv : reg) as C27.
    split; [rewrite C29; f_equal; rewrite faddr_add; cbn; lia|]. split; [rewrite C5; f_equal; rewrite faddr_add; cbn; lia|].
    split; [rewrite C1; f_equal; lia|]. split; [rewrite C13; f_equal; lia|].
    split; [rewrite C27; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
Qed.

(* [comment removed for export] *)
Lemma w3_loop : forall k SV m ob fr fout rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 29 = zw (faddr WB P0 fr) -> getr regs 5 = zw (faddr WB P0 fr) -> getr regs 1 = zw (P0 + fout) -> getr regs 13 = zw (P0 + fout) ->
  getr regs 27 = zw (3 * Z.of_nat k + rem) ->
  (1 <= k)%nat -> 0 <= rem <= 2 -> 3 * Z.of_nat k + rem < 2 ^ 17 -> 0 <= fout -> fout + 3 * Z.of_nat k <= ON ->
  srcn_ok WN fout fr (3 * Z.of_nat k) ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit (is_window s) fr ob fout (3 * k))
   /\ getr R 29 = zw (faddr WB P0 (fr_add fr (3 * k))) /\ getr R 1 = zw (P0 + (fout + 3 * Z.of_nat k)) /\ getr R 27 = zw rem
   /\ (forall q, reg_in q [1; 5; 6; 7; 9; 13; 23; 27; 29]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob fr fout rem regs HK HM H29 H5 H1 H13 H27 Hk Hrem Hlen Hfout HfoutN Hsrc; [lia|].
  assert (Hs3 : srcn_ok WN fout fr 3) by (destruct fr; cbn in Hsrc |- *; lia).
  destruct (w3_trip SV m ob fr fout (3 * Z.of_nat (Datatypes.S k) + rem) regs HK HM H29 H5 H1 H13 H27 ltac:(lia) Hfout ltac:(lia) Hs3)
    as (R1 & m1 & Hms1 & HK1 & HM1 & A29 & A5 & A1 & A13 & A27 & Hfr1).
  destruct k as [|k'].
  - replace (2 <? 3 * Z.of_nat 1 + rem - 3) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM1|].
    split; [exact A29|]. split; [rewrite A1; f_equal; lia|]. split; [rewrite A27; f_equal; lia| exact Hfr1].
  - replace (2 <? 3 * Z.of_nat (Datatypes.S (Datatypes.S k')) + rem - 3) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH SV m1 (cblit (is_window s) fr ob fout 3) (fr_add fr 3) (fout + 3) rem R1 HK1 HM1
                 A29 A5 A1 A13 ltac:(rewrite A27; f_equal; lia) ltac:(lia) Hrem ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B29 & B1 & B27 & Hfr2).
    { pose proof (srcn_ok_adv fout fr (3 * Z.of_nat (Datatypes.S (Datatypes.S k'))) 3 Hsrc ltac:(lia)) as H.
      replace (3 * Z.of_nat (Datatypes.S (Datatypes.S k')) - Z.of_nat 3) with (3 * Z.of_nat (Datatypes.S k')) in H by lia.
      replace (fout + Z.of_nat 3) with (fout + 3) in H by lia. exact H. }
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|].
    split; [replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia; rewrite cblit_add;
            replace (fout + Z.of_nat 3) with (fout + 3) by lia; exact HM2|].
    assert (EFR : fr_add fr (3 * Datatypes.S (Datatypes.S k')) = fr_add (fr_add fr 3) (3 * Datatypes.S k')).
    { replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia. apply fr_add_add. }
    rewrite EFR. split; [exact B29|]. split; [rewrite B1; f_equal; lia|]. split; [exact B27|].
    fr_chain2 Hfr2 Hfr1.
Qed.

(* [comment removed for export] *)
Lemma w3_tail : forall SV m ob fr fout rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 29 = zw (faddr WB P0 fr) -> getr regs 1 = zw (P0 + fout) -> getr regs 27 = zw rem ->
  0 <= rem <= 2 -> 0 <= fout -> fout + rem <= ON -> srcn_ok WN fout fr rem ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit (is_window s) fr ob fout (Z.to_nat rem))
   /\ getr R 22 = zw (P0 + (fout + rem))
   /\ (forall q, reg_in q [5; 13; 22]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob fr fout rem regs HK HM H29 H1 H27 Hrem Hfout HfoutN Hsrc.
  pose proof HK as HK'. kr_destr HK. clear_layout. pose proof (MEMI_len SV m ob HM) as HL.
  assert (Fa : 0 <= faddr WB P0 fr < 2 ^ 63) by (destruct fr; cbn in Hsrc |- *; lia).
  destruct (Z.eq_dec rem 0) as [R0E|RNZ].
  - subst rem.
    symex s6u_segs fastC6 4%nat [true] NoReads [(29, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (27, ELit 0)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32)] NoRegions [faddr WB P0 fr; P0; fout] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R, m. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [cbn [Z.to_nat cblit]; exact HM|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
  - assert (HWB : match fr with FWin _ => 0 < WB | FOut _ => True end) by (destruct fr; [apply HWpos; cbn in Hsrc; lia| exact I]).
    pose proof (srcn_src_ok fout fr rem 0 Hsrc ltac:(lia)) as S0. cbn [fr_add Z.of_nat] in S0. rewrite Z.add_0_r in S0.
    pose proof (faddr_range C fout fr S0 ltac:(lia)) as [Fa0 Fa1].
    assert (Fa2 : 1 <= faddr WB P0 fr) by (destruct fr; cbn in S0, HWB |- *; lia).
    pose proof (faddr_disj C fout fr S0 ltac:(lia)) as Fd.
    pose proof (fval_byte C SV m ob fout fr HM S0 ltac:(lia)) as [Fv0 Fv1].
    pose proof (src_read C SV m ob fout fr _ HM S0 ltac:(lia) eq_refl) as RD0.
    pose proof (MEMI_map_P SV m ob HM) as WP.
    destruct (Z.eq_dec rem 1) as [R1E|R2E].
    + subst rem.
      symex s6u_segs fastC6 8%nat [false; false; false; true] [RVal (EVar 35%nat)]
        [(29, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (27, ELit 1); (18, ELit 2); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
        [faddr WB P0 fr; P0; fout; fval (is_window s) ob fr] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) R HR Hfr Hms.
      all: try side. all: guards.
      exists R. eexists. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      split; [cbn [Z.to_nat Pos.to_nat cblit]; apply (MEMI_cp1 C); [exact HM | lia | lia]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
    + assert (R2 : rem = 2) by lia. subst rem.
      symex s6u_segs fastC6 8%nat [false; false; false; false] [RVal (EVar 35%nat)]
        [(29, EVar 32%nat); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (27, ELit 2); (18, ELit 2); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
        [faddr WB P0 fr; P0; fout; fval (is_window s) ob fr] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try side. all: guards.
      pose proof (MEMI_cp1 C SV m ob fout _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
      clear WP RD0 Fd.
      set (m1 := wbytes m _ _) in Hms1, HM1. set (ob1 := arr_set ob fout _) in HM1.
      symex_reg HR1 (13%bv : reg) as A13. symex_reg HR1 (22%bv : reg) as A22.
      assert (A1 : getr R1 1 = zw (P0 + fout)) by (rewrite (Hfr1 1%bv eq_refl); exact H1).
      assert (A8 : getr R1 8 = zw (-1)) by (rewrite (Hfr1 8%bv eq_refl); exact K8).
      pose proof (srcn_src_ok fout fr 2 1 Hsrc ltac:(lia)) as S1. cbn [fr_add Z.of_nat] in S1. change (Z.of_nat 1) with 1 in S1.
      pose proof (faddr_disj C (fout + 1) (from_succ fr) S1 ltac:(lia)) as Fd. rewrite faddr_succ in Fd.
      pose proof (fval_byte C SV m1 ob1 (fout + 1) (from_succ fr) HM1 S1 ltac:(lia)) as [Fv10 Fv11].
      pose proof (src_read C SV m1 ob1 (fout + 1) (from_succ fr) (faddr WB P0 fr + 1) HM1 S1 ltac:(lia) ltac:(rewrite faddr_succ; reflexivity)) as RD1.
      pose proof (MEMI_map_P SV m1 ob1 HM1) as WP.
      symex s6u_segs fastC6 8%nat [false; false] [RVal (EVar 35%nat)]
        [(13, EAdd (EVar 32%nat) (ELit 1)); (22, EAdd (EAdd (EVar 33%nat) (EVar 34%nat)) (ELit 1)); (1, EAdd (EVar 33%nat) (EVar 34%nat)); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^32); (35%nat, 256)] NoRegions
        [faddr WB P0 fr; P0; fout; fval (is_window s) ob1 (from_succ fr)] NoVals F0 F0'
        (mkst R1 ((waddr! (AddrU.f_inflate_fast + 0x6fc)) : word) m1 s6u_rom) R2 HR2 Hfr2 Hms2.
      all: try side. all: guards.
      pose proof (MEMI_cp1 C SV m1 ob1 (fout + 1) _ HM1 ltac:(lia) (conj Fv10 Fv11)) as HM2.
      replace (P0 + fout + 1) with (P0 + (fout + 1)) in Hms2 by lia.
      assert (HF : forall q, reg_in q [5; 13; 22]%bv = false -> getr R2 q = getr regs q) by fr_chain2 Hfr2 Hfr1.
      exists R2. eexists. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
      split; [subst ob1; cbn [Z.to_nat Pos.to_nat cblit]; exact HM2|].
      split; [symex_reg HR2 (22%bv : reg) as A; rewrite A; f_equal; lia| exact HF].
Qed.

(* [comment removed for export] *)
Lemma w3_pre : forall m a o regs,
  KR regs -> getr regs 29 = zw a -> getr regs 1 = zw o -> 0 <= a < 2 ^ 63 -> 0 <= o < 2 ^ 63 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x664)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x66c)) : word) m s6u_rom)
   /\ KR R /\ getr R 13 = zw o /\ getr R 5 = zw a /\ (forall q, reg_in q [5; 13]%bv = false -> getr R q = getr regs q).
Proof.
  intros m a o regs HK H29 H1 Ha Ho. pose proof HK as HK'. kr_destr HK. clear_layout.
  symex s6u_segs fastC6 2%nat NoDirs NoReads [(29, EVar 32%nat); (1, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)] NoRegions [a; o] NoVals F0 F0'
    (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x664)) : word) m s6u_rom) R HR Hfr Hms.
  all: try side.
  exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (5%bv : reg) as A'; rewrite A'; reflexivity| fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma tail_sim : forall SV m f regs,
  KR regs -> MEMI SV m (f_ob f) ->
  getr regs 29 = zw (faddr WB P0 (f_from f)) -> getr regs 1 = zw (P0 + f_out f) -> getr regs 27 = zw (f_len f) ->
  0 <= f_len f <= 2 -> 0 <= f_out f -> f_out f + f_len f <= ON -> srcn_ok WN (f_out f) (f_from f) (f_len f) ->
  let f' := copy_tail X f in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 22 = zw (P0 + f_out f')
   /\ (forall q, reg_in q [5; 13; 22]%bv = false -> getr R q = getr regs q)
   /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.
Proof.
  intros SV m f regs HK HM H29 H1 H27 Hlen Hfo Hfon Hsrc f'. subst f'. rewrite copy_tail_cpn by lia.
  destruct (w3_tail SV m (f_ob f) (f_from f) (f_out f) (f_len f) regs HK HM H29 H1 H27 Hlen Hfo Hfon Hsrc)
    as (R & m' & Hms & HK' & HM' & A22 & Hfr).
  exists R, m'. split; [exact Hms|]. split; [exact HK'|].
  rewrite cpn_ob, cpn_in, cpn_hold, cpn_bits, cpn_out, cpn_dist. cbn [x_window ffx_of].
  split; [exact HM'|]. split; [rewrite A22; f_equal; lia|]. split; [exact Hfr|]. repeat split; lia.
Qed.

Lemma w3 : w3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Proof.
  intros SV m f regs HK HM H29 H1 H27 Hlen Hbeg Hfon Hsrc. cbv zeta. rewrite copy_while3_cpn by lia.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)) as Hq0.
  destruct (Z.ltb_spec (f_len f) 3) as [Hlt|Hge].
  - (* [comment removed for export] *)
    rewrite (Z.div_small (f_len f) 3), (Z.mod_small (f_len f) 3) by lia. cbn [Z.mul Z.to_nat cpn]. rewrite fset_len_id.
    destruct (tail_sim SV m f regs HK HM H29 H1 H27 ltac:(lia) ltac:(lia) Hfon Hsrc) as (R2 & m2 & Hms2 & HK2 & HM2 & B22 & Hfr2 & E).
    exists R2, m2. split; [exact Hms2|]. split; [exact HK2|]. split; [exact HM2|]. split; [exact B22|]. split; [fr_weak Hfr2 | exact E].
  - assert (Fa : 0 <= faddr WB P0 (f_from f) < 2 ^ 63) by (destruct (f_from f); cbn in Hsrc |- *; lia).
    destruct (w3_pre m (faddr WB P0 (f_from f)) (P0 + f_out f) regs HK H29 H1 Fa ltac:(lia)) as (R1 & Hms1 & HK1 & A13 & A5 & Hfr1).
    set (k := Z.to_nat (f_len f / 3)).
    assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
    assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; lia).
    destruct (w3_loop k SV m (f_ob f) (f_from f) (f_out f) (f_len f mod 3) R1 HK1 HM ltac:(via1 Hfr1 H29) A5 ltac:(via1 Hfr1 H1) A13
                ltac:(rewrite (Hfr1 27%bv eq_refl), H27; f_equal; lia) Hk ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(apply (srcn_ok_le _ _ _ _ Hsrc); lia))
      as (R3 & m3 & Hms3 & HK3 & HM3 & C29 & C1 & C27 & Hfr3).
    set (f1 := fset_len (cpn X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)).
    assert (Ef1 : f_ob f1 = cblit (is_window s) (f_from f) (f_ob f) (f_out f) (3 * k) /\ f_from f1 = fr_add (f_from f) (3 * k)
                  /\ f_out f1 = f_out f + 3 * Z.of_nat k /\ f_len f1 = f_len f mod 3
                  /\ f_in f1 = f_in f /\ f_hold f1 = f_hold f /\ f_bits f1 = f_bits f /\ f_dist f1 = f_dist f).
    { subst f1. destruct (fset_len_fields (cpn X (Z.to_nat (3 * (f_len f / 3))) f) (f_len f mod 3)) as (-> & -> & -> & -> & -> & -> & -> & ->).
      rewrite cpn_ob, cpn_from, cpn_out, cpn_in, cpn_hold, cpn_bits, cpn_dist.
      replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat by lia. cbn [x_window ffx_of]. repeat split; lia. }
    destruct Ef1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
    destruct (tail_sim SV m3 f1 R3 HK3 ltac:(rewrite E1; exact HM3) ltac:(rewrite E2; exact C29) ltac:(rewrite E3; exact C1) ltac:(rewrite E4; exact C27)
                ltac:(rewrite E4; lia) ltac:(lia) ltac:(rewrite E3, E4; lia)
                ltac:(rewrite E3, E2, E4; replace (f_out f + 3 * Z.of_nat k) with (f_out f + Z.of_nat (3 * k)) by lia;
                      replace (f_len f mod 3) with (f_len f - Z.of_nat (3 * k)) by lia; apply srcn_ok_adv; [exact Hsrc | lia]))
      as (R5 & m5 & Hms5 & HK5 & HM5 & D22 & Hfr5 & E).
    exists R5, m5. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms3 | exact Hms5]. }
    split; [exact HK5|]. split; [exact HM5|]. split; [exact D22|].
    split; [fr_chain3 Hfr5 Hfr3 Hfr1|].
    rewrite E5, E6, E7, E3, E8, E4 in E. destruct E as (? & ? & ? & ? & ?). repeat split; try assumption. lia.
Qed.

(* [comment removed for export] *)
Lemma w3A : w3A_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB).
Proof.
  intros m a o len regs HK H29 H22 H27 Hlen Ho. pose proof HK as HK'. kr_destr HK. clear_layout.
  destruct (Z.ltb_spec len 3) as [L3|L3].
  - symex s6u_segs fastC6 3%nat [true] NoReads [(22, EVar 32%nat); (27, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^17)] NoRegions [o; len] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x658)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 29%bv eq_refl); exact H29|]. split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
  - symex s6u_segs fastC6 3%nat [false] NoReads [(22, EVar 32%nat); (27, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^17)] NoRegions [o; len] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x658)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [rewrite (Hfr 29%bv eq_refl); exact H29|]. split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity| fr_weak Hfr].
Qed.

Lemma w3B : w3B_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Proof.
  intros SV m ob o len regs HK HM Hslot H13 H27 Hlen Ho.
  pose proof (fcells_get s6u_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) Hslot) as Hc40. unfold cell in Hc40.
  pose proof HK as HK'. kr_destr HK. pose proof Hmap_sp as Wsp. unfold mapped in Wsp. clear_layout. clear HM.
  destruct (Z.ltb_spec len 3) as [L3|L3].
  - symex s6u_segs fastC6 5%nat [true] [RVal (EVar 34%nat)] [(13, EVar 32%nat); (27, EVar 33%nat); (2, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63)] NoRegions [o; len; WB; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x71c)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; reflexivity|]. split; [symex_reg HR (1%bv : reg) as A'; rewrite A'; reflexivity| fr_weak Hfr].
  - symex s6u_segs fastC6 5%nat [false] [RVal (EVar 34%nat)] [(13, EVar 32%nat); (27, EVar 33%nat); (2, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^17); (34%nat, 2^63); (35%nat, 2^63)] NoRegions [o; len; WB; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x71c)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; reflexivity|]. split; [symex_reg HR (1%bv : reg) as A'; rewrite A'; reflexivity| fr_weak Hfr].
Qed.

Lemma w3J : w3J_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB).
Proof.
  intros m dist fout len regs HK H13 H1 H23 H27 Hlen Hdist Hfout Hdf. pose proof HK as HK'. kr_destr HK. clear_layout.
  destruct (Z.ltb_spec len 3) as [L3|L3].
  - symex s6u_segs fastC6 5%nat [false; false] NoReads [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (1, EAdd (EVar 32%nat) (EVar 33%nat)); (23, EVar 34%nat); (27, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^17)] NoRegions [P0; fout; dist; len] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; f_equal; lia|]. split; [rewrite (Hfr 1%bv eq_refl); exact H1| fr_weak Hfr].
  - symex s6u_segs fastC6 5%nat [false; true] NoReads [(13, EAdd (EVar 32%nat) (EVar 33%nat)); (1, EAdd (EVar 32%nat) (EVar 33%nat)); (23, EVar 34%nat); (27, EVar 35%nat)]
      [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^17)] NoRegions [P0; fout; dist; len] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; f_equal; lia|]. split; [rewrite (Hfr 1%bv eq_refl); exact H1| fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma do3_trip : forall SV m ob dist fo0 i len regs,
  KR regs -> MEMI SV m ob ->
  getr regs 22 = zw (P0 + fo0) -> getr regs 29 = zw (P0 + fo0 - dist) -> getr regs 5 = zw i -> getr regs 27 = zw len ->
  3 <= len < 2 ^ 17 -> 1 <= dist < 2 ^ 17 -> dist <= fo0 -> 0 <= i < 2 ^ 32 -> fo0 + i + 3 <= ON ->
  let fout := fo0 + i in
  let ob' := cblit (is_window s) (FOut (fout - dist)) ob fout 3 in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x4d4)) : word) m s6u_rom)
                 (mkst R (if 2 <? len - 3 then ((waddr! (AddrU.f_inflate_fast + 0x4d4)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x528)) : word)) m' s6u_rom)
   /\ KR R /\ MEMI SV m' ob'
   /\ getr R 5 = zw (i + 3) /\ getr R 27 = zw (len - 3)
   /\ (forall q, reg_in q [5; 6; 7; 9; 13; 23; 27]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob dist fo0 i len regs HK HM H22 H29 H5 H27 Hlen Hdist Hdf Hi Hfo3 fout ob'. subst fout.
  pose proof HK as HK'. kr_destr HK. clear_layout.
  set (fr := FOut (fo0 + i - dist)) in ob'.
  assert (Hsrc : srcn_ok WN (fo0 + i) fr 3) by (subst fr; cbn; lia).
  (* [comment removed for export] *)
  pose proof (srcn_src_ok (fo0 + i) fr 3 0 Hsrc ltac:(lia)) as S0. cbn [fr_add Z.of_nat] in S0. rewrite Z.add_0_r in S0.
  pose proof (faddr_disj C (fo0 + i) fr S0 ltac:(lia)) as Fd.
  pose proof (fval_byte C SV m ob (fo0 + i) fr HM S0 ltac:(lia)) as [Fv0 Fv1].
  pose proof (src_read C SV m ob (fo0 + i) fr (P0 + fo0 - dist + i) HM S0 ltac:(lia) ltac:(subst fr; cbn [faddr]; lia)) as RD0.
  pose proof (MEMI_map_P SV m ob HM) as WP.
  symex s6u_segs fastC6 10%nat [false; false; false; false] [RVal (EVar 36%nat)]
    [(22, EAdd (EVar 32%nat) (EVar 33%nat)); (29, ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)); (5, EVar 35%nat); (18, ELit 2); (8, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^32); (36%nat, 256)] NoRegions
    [P0; fo0; dist; i; fval (is_window s) ob fr] NoVals F0 F0'
    (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x4d4)) : word) m s6u_rom) R1 HR1 Hfr1 Hms1.
  all: try side. all: guards.
  pose proof (MEMI_cp1 C SV m ob (fo0 + i) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
  clear WP RD0 Fd.
  replace (P0 + fo0 + i) with (P0 + (fo0 + i)) in Hms1 by lia.
  set (m1 := wbytes m _ _) in Hms1, HM1. set (ob1 := arr_set ob (fo0 + i) _) in HM1.
  symex_reg HR1 (7%bv : reg) as A7. symex_reg HR1 (6%bv : reg) as A6. symex_reg HR1 (9%bv : reg) as A9. symex_reg HR1 (13%bv : reg) as A13.
  assert (A8 : getr R1 8 = zw (-1)) by (rewrite (Hfr1 8%bv eq_refl); exact K8).
  (* [comment removed for export] *)
  pose proof (srcn_src_ok (fo0 + i) fr 3 1 Hsrc ltac:(lia)) as S1. cbn [fr_add Z.of_nat] in S1. change (Z.of_nat 1) with 1 in S1.
  pose proof (faddr_disj C (fo0 + i + 1) (from_succ fr) S1 ltac:(lia)) as Fd. rewrite faddr_succ in Fd.
  pose proof (fval_byte C SV m1 ob1 (fo0 + i + 1) (from_succ fr) HM1 S1 ltac:(lia)) as [Fv10 Fv11].
  pose proof (src_read C SV m1 ob1 (fo0 + i + 1) (from_succ fr) (P0 + fo0 - dist + i + 1) HM1 S1 ltac:(lia)
                ltac:(rewrite faddr_succ; subst fr; cbn [faddr]; lia)) as RD1.
  pose proof (MEMI_map_P SV m1 ob1 HM1) as WP.
  symex s6u_segs fastC6 6%nat [false; false] [RVal (EVar 36%nat)]
    [(7, EAdd (EAdd (ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)) (EVar 35%nat)) (ELit 1));
     (6, EAdd (ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)) (EVar 35%nat));
     (9, EAdd (EAdd (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 35%nat)) (ELit 1)); (13, EAdd (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 35%nat)); (8, ELit (-1))]
    [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^32); (36%nat, 256)] NoRegions
    [P0; fo0; dist; i; fval (is_window s) ob1 (from_succ fr)] NoVals F0 F0'
    (mkst R1 ((waddr! (AddrU.f_inflate_fast + 0x4fc)) : word) m1 s6u_rom) R2 HR2 Hfr2 Hms2.
  all: try side. all: guards.
  pose proof (MEMI_cp1 C SV m1 ob1 (fo0 + i + 1) _ HM1 ltac:(lia) (conj Fv10 Fv11)) as HM2.
  clear WP RD1 Fd.
  replace (P0 + fo0 + i + 1) with (P0 + (fo0 + i + 1)) in Hms2 by lia.
  set (m2 := wbytes m1 _ _) in Hms2, HM2. set (ob2 := arr_set ob1 (fo0 + i + 1) _) in HM2.
  symex_reg HR2 (6%bv : reg) as B6. symex_reg HR2 (13%bv : reg) as B13.
  assert (B27 : getr R2 27 = zw len) by (rewrite (Hfr2 27%bv eq_refl), (Hfr1 27%bv eq_refl); exact H27).
  assert (B5 : getr R2 5 = zw i) by (rewrite (Hfr2 5%bv eq_refl), (Hfr1 5%bv eq_refl); exact H5).
  assert (B18 : getr R2 18 = zw 2) by (rewrite (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); exact K18).
  (* [comment removed for export] *)
  pose proof (srcn_src_ok (fo0 + i) fr 3 2 Hsrc ltac:(lia)) as S2. cbn [fr_add Z.of_nat] in S2. change (Z.of_nat 2) with 2 in S2.
  pose proof (faddr_disj C (fo0 + i + 2) (from_succ (from_succ fr)) S2 ltac:(lia)) as Fd. rewrite !faddr_succ in Fd.
  pose proof (fval_byte C SV m2 ob2 (fo0 + i + 2) (from_succ (from_succ fr)) HM2 S2 ltac:(lia)) as [Fv20 Fv21].
  pose proof (src_read C SV m2 ob2 (fo0 + i + 2) (from_succ (from_succ fr)) (P0 + fo0 - dist + i + 2) HM2 S2 ltac:(lia)
                ltac:(rewrite !faddr_succ; subst fr; cbn [faddr]; lia)) as RD2.
  pose proof (MEMI_map_P SV m2 ob2 HM2) as WP.
  assert (Eob : ob' = arr_set ob2 (fo0 + i + 2) (fval (is_window s) ob2 (from_succ (from_succ fr)))).
  { subst ob' ob2 ob1. cbn [cblit]. f_equal. lia. }
  rewrite Eob. clear Eob.
  destruct (Z.ltb_spec 2 (len - 3)) as [Hc|Hc].
  - symex s6u_segs fastC6 5%nat [true] [RVal (EVar 36%nat)]
      [(6, EAdd (EAdd (ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)) (EVar 35%nat)) (ELit 2));
       (13, EAdd (EAdd (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 35%nat)) (ELit 2)); (27, EVar 37%nat); (5, EVar 35%nat); (18, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^32); (36%nat, 256); (37%nat, 2^17)] NoRegions
      [P0; fo0; dist; i; fval (is_window s) ob2 (from_succ (from_succ fr)); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrU.f_inflate_fast + 0x514)) : word) m2 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: guards.
    pose proof (MEMI_cp1 C SV m2 ob2 (fo0 + i + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fo0 + i + 2) with (P0 + (fo0 + i + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [5; 6; 7; 9; 13; 23; 27]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (5%bv : reg) as C5. symex_reg HR3 (27%bv : reg) as C27.
    split; [rewrite C5; f_equal; lia|]. split; [rewrite C27; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
  - symex s6u_segs fastC6 5%nat [false] [RVal (EVar 36%nat)]
      [(6, EAdd (EAdd (ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)) (EVar 35%nat)) (ELit 2));
       (13, EAdd (EAdd (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 35%nat)) (ELit 2)); (27, EVar 37%nat); (5, EVar 35%nat); (18, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^32); (36%nat, 256); (37%nat, 2^17)] NoRegions
      [P0; fo0; dist; i; fval (is_window s) ob2 (from_succ (from_succ fr)); len] NoVals F0 F0'
      (mkst R2 ((waddr! (AddrU.f_inflate_fast + 0x514)) : word) m2 s6u_rom) R3 HR3 Hfr3 Hms3.
    all: try side. all: guards.
    pose proof (MEMI_cp1 C SV m2 ob2 (fo0 + i + 2) _ HM2 ltac:(lia) (conj Fv20 Fv21)) as HM3.
    replace (P0 + fo0 + i + 2) with (P0 + (fo0 + i + 2)) in Hms3 by lia.
    assert (HF : forall q, reg_in q [5; 6; 7; 9; 13; 23; 27]%bv = false -> getr R3 q = getr regs q) by fr_chain3 Hfr3 Hfr2 Hfr1.
    exists R3. eexists. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. exact Hms3. }
    split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
    split; [exact HM3|].
    symex_reg HR3 (5%bv : reg) as C5. symex_reg HR3 (27%bv : reg) as C27.
    split; [rewrite C5; f_equal; lia|]. split; [rewrite C27; f_equal; rewrite ?szwrap32_small by lia; lia|]. exact HF.
Qed.

(* [comment removed for export] *)
Lemma do3_loop : forall k SV m ob dist fo0 i rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 22 = zw (P0 + fo0) -> getr regs 29 = zw (P0 + fo0 - dist) -> getr regs 5 = zw i -> getr regs 27 = zw (3 * Z.of_nat k + rem) ->
  (1 <= k)%nat -> 0 <= rem <= 2 -> 3 * Z.of_nat k + rem < 2 ^ 17 -> 1 <= dist < 2 ^ 17 -> dist <= fo0 -> 0 <= i -> i + 3 * Z.of_nat k < 2 ^ 17 -> fo0 + i + 3 * Z.of_nat k <= ON ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x4d4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x528)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) (3 * k))
   /\ getr R 5 = zw (i + 3 * Z.of_nat k) /\ getr R 27 = zw rem
   /\ (forall q, reg_in q [5; 6; 7; 9; 13; 23; 27]%bv = false -> getr R q = getr regs q).
Proof.
  induction k as [|k IH]; intros SV m ob dist fo0 i rem regs HK HM H22 H29 H5 H27 Hk Hrem Hlen Hdist Hdf Hi Hik HfoN; [lia|].
  destruct (do3_trip SV m ob dist fo0 i (3 * Z.of_nat (Datatypes.S k) + rem) regs HK HM H22 H29 H5 H27 ltac:(lia) Hdist Hdf ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HK1 & HM1 & A5 & A27 & Hfr1).
  destruct k as [|k'].
  - replace (2 <? 3 * Z.of_nat 1 + rem - 3) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM1|].
    split; [rewrite A5; f_equal; lia|]. split; [rewrite A27; f_equal; lia| exact Hfr1].
  - replace (2 <? 3 * Z.of_nat (Datatypes.S (Datatypes.S k')) + rem - 3) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH SV m1 (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) 3) dist fo0 (i + 3) rem R1 HK1 HM1
                 ltac:(via1 Hfr1 H22) ltac:(via1 Hfr1 H29) A5 ltac:(rewrite A27; f_equal; lia) ltac:(lia) Hrem ltac:(lia) Hdist Hdf ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B5 & B27 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|].
    split; [replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia; rewrite cblit_add, fr_add_out;
            replace (fo0 + i - dist + Z.of_nat 3) with (fo0 + (i + 3) - dist) by lia; replace (fo0 + i + Z.of_nat 3) with (fo0 + (i + 3)) by lia; exact HM2|].
    split; [rewrite B5; f_equal; lia|]. split; [exact B27|]. fr_chain2 Hfr2 Hfr1.
Qed.

(* [comment removed for export] *)
Lemma do3_tail : forall SV m ob dist fo0 i rem regs,
  KR regs -> MEMI SV m ob ->
  getr regs 22 = zw (P0 + fo0) -> getr regs 29 = zw (P0 + fo0 - dist) -> getr regs 5 = zw i -> getr regs 27 = zw rem ->
  0 <= rem <= 2 -> 1 <= dist < 2 ^ 17 -> dist <= fo0 -> 0 <= i < 2 ^ 17 -> fo0 + i + rem <= ON ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x528)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
   /\ KR R /\ MEMI SV m' (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) (Z.to_nat rem))
   /\ getr R 22 = zw (P0 + (fo0 + i + rem))
   /\ (forall q, reg_in q [5; 6; 13; 22]%bv = false -> getr R q = getr regs q).
Proof.
  intros SV m ob dist fo0 i rem regs HK HM H22 H29 H5 H27 Hrem Hdist Hdf Hi HfoN.
  pose proof HK as HK'. kr_destr HK. clear_layout. pose proof (MEMI_len SV m ob HM) as HL.
  destruct (Z.eq_dec rem 0) as [R0E|RNZ].
  - subst rem.
    symex s6u_segs fastC6 2%nat [true] NoReads [(22, EAdd (EVar 32%nat) (EVar 33%nat)); (5, EVar 35%nat); (27, ELit 0)]
      [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^17)] NoRegions [P0; fo0; dist; i] NoVals F0 F0'
      (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x528)) : word) m s6u_rom) R HR Hfr Hms.
    all: try side. all: guards.
    exists R, m. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
    split; [cbn [Z.to_nat cblit]; exact HM|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
  - set (fr := FOut (fo0 + i - dist)).
    assert (Hsrc : srcn_ok WN (fo0 + i) fr rem) by (subst fr; cbn; lia).
    pose proof (srcn_src_ok (fo0 + i) fr rem 0 Hsrc ltac:(lia)) as S0. cbn [fr_add Z.of_nat] in S0. rewrite Z.add_0_r in S0.
    pose proof (faddr_disj C (fo0 + i) fr S0 ltac:(lia)) as Fd.
    pose proof (fval_byte C SV m ob (fo0 + i) fr HM S0 ltac:(lia)) as [Fv0 Fv1].
    pose proof (src_read C SV m ob (fo0 + i) fr (P0 + fo0 - dist + i) HM S0 ltac:(lia) ltac:(subst fr; cbn [faddr]; lia)) as RD0.
    pose proof (MEMI_map_P SV m ob HM) as WP.
    destruct (Z.eq_dec rem 1) as [R1E|R2E].
    + subst rem.
      symex s6u_segs fastC6 10%nat [false; false; false; true] [RVal (EVar 36%nat)]
        [(22, EAdd (EVar 32%nat) (EVar 33%nat)); (29, ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)); (5, EVar 35%nat); (27, ELit 1); (18, ELit 2); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^17); (36%nat, 256)] NoRegions
        [P0; fo0; dist; i; fval (is_window s) ob fr] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x528)) : word) m s6u_rom) R HR Hfr Hms.
      all: try side. all: guards.
      exists R. eexists. split; [exact Hms|]. split; [eapply KREGS6_frame; [ | exact HK' | exact Hfr]; reflexivity|].
      split; [cbn [Z.to_nat Pos.to_nat cblit]; replace (P0 + fo0 + i) with (P0 + (fo0 + i)) by lia; apply (MEMI_cp1 C); [exact HM | lia | lia]|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; lia| fr_weak Hfr].
    + assert (R2 : rem = 2) by lia. subst rem.
      symex s6u_segs fastC6 9%nat [false; false; false; false] [RVal (EVar 36%nat)]
        [(22, EAdd (EVar 32%nat) (EVar 33%nat)); (29, ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)); (5, EVar 35%nat); (27, ELit 2); (18, ELit 2); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^17); (36%nat, 256)] NoRegions
        [P0; fo0; dist; i; fval (is_window s) ob fr] NoVals F0 F0'
        (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x528)) : word) m s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try side. all: guards.
      pose proof (MEMI_cp1 C SV m ob (fo0 + i) _ HM ltac:(lia) (conj Fv0 Fv1)) as HM1.
      clear WP RD0 Fd.
      replace (P0 + fo0 + i) with (P0 + (fo0 + i)) in Hms1 by lia.
      set (m1 := wbytes m _ _) in Hms1, HM1. set (ob1 := arr_set ob (fo0 + i) _) in HM1.
      symex_reg HR1 (5%bv : reg) as A5. symex_reg HR1 (22%bv : reg) as A22. symex_reg HR1 (13%bv : reg) as A13.
      assert (A8 : getr R1 8 = zw (-1)) by (rewrite (Hfr1 8%bv eq_refl); exact K8).
      pose proof (srcn_src_ok (fo0 + i) fr 2 1 Hsrc ltac:(lia)) as S1. cbn [fr_add Z.of_nat] in S1. change (Z.of_nat 1) with 1 in S1.
      pose proof (faddr_disj C (fo0 + i + 1) (from_succ fr) S1 ltac:(lia)) as Fd. rewrite faddr_succ in Fd.
      pose proof (fval_byte C SV m1 ob1 (fo0 + i + 1) (from_succ fr) HM1 S1 ltac:(lia)) as [Fv10 Fv11].
      pose proof (src_read C SV m1 ob1 (fo0 + i + 1) (from_succ fr) (P0 + fo0 - dist + i + 1) HM1 S1 ltac:(lia)
                    ltac:(rewrite faddr_succ; subst fr; cbn [faddr]; lia)) as RD1.
      pose proof (MEMI_map_P SV m1 ob1 HM1) as WP.
      symex s6u_segs fastC6 8%nat [false; false] [RVal (EVar 36%nat)]
        [(22, EAdd (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 35%nat)); (5, EAdd (ESub (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 34%nat)) (EVar 35%nat));
         (13, EAdd (EAdd (EAdd (EVar 32%nat) (EVar 33%nat)) (EVar 35%nat)) (ELit 1)); (8, ELit (-1))]
        [(32%nat, 2^63); (33%nat, 2^32); (34%nat, 2^17); (35%nat, 2^17); (36%nat, 256)] NoRegions
        [P0; fo0; dist; i; fval (is_window s) ob1 (from_succ fr)] NoVals F0 F0'
        (mkst R1 ((waddr! (AddrU.f_inflate_fast + 0x54c)) : word) m1 s6u_rom) R2 HR2 Hfr2 Hms2.
      all: try side. all: guards.
      pose proof (MEMI_cp1 C SV m1 ob1 (fo0 + i + 1) _ HM1 ltac:(lia) (conj Fv10 Fv11)) as HM2.
      replace (P0 + fo0 + i + 1) with (P0 + (fo0 + i + 1)) in Hms2 by lia.
      assert (HF : forall q, reg_in q [5; 6; 13; 22]%bv = false -> getr R2 q = getr regs q) by fr_chain2 Hfr2 Hfr1.
      exists R2. eexists. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [eapply KREGS6_frame; [ | exact HK' | exact HF]; reflexivity|].
      split; [subst ob1; cbn [Z.to_nat Pos.to_nat cblit]; exact HM2|].
      split; [symex_reg HR2 (22%bv : reg) as A; rewrite A; f_equal; lia| exact HF].
Qed.

Lemma do3 : do3_stmt (sp:=sp) (s:=s) (c:=c) (r:=r) (ZP:=ZP) (S:=S) (I0:=I0) (P0:=P0) (WB:=WB) (mem:=mem).
Proof.
  intros SV m f regs HK HM H22 H29 H5 H27 Hlen Hdist Hdf Hbeg Hfon. cbv zeta.
  pose proof (proj1 (ffx_beg_range C)) as Hxbeg0'.
  set (f0 := fset_from f (FOut (f_out f - f_dist f))).
  destruct (fset_from_fields f (FOut (f_out f - f_dist f))) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8). fold f0 in F1, F2, F3, F4, F5, F6, F7, F8.
  rewrite copy_do3_cpn by (rewrite F4; lia). rewrite F4.
  pose proof (Z.div_mod (f_len f) 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound (f_len f) 3 ltac:(lia)) as Hm3.
  set (k := Z.to_nat (f_len f / 3)).
  assert (Hk : (1 <= k)%nat) by (subst k; assert (1 <= f_len f / 3) by (apply Z.div_le_lower_bound; lia); lia).
  assert (Hk3 : 3 * Z.of_nat k = 3 * (f_len f / 3)) by (subst k; pose proof (Z.div_pos (f_len f) 3 ltac:(lia) ltac:(lia)); lia).
  destruct (do3_loop k SV m (f_ob f) (f_dist f) (f_out f) 0 (f_len f mod 3) regs HK HM H22 H29 H5 ltac:(rewrite H27; f_equal; lia)
              Hk ltac:(lia) ltac:(lia) Hdist Hdf ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & m3 & Hms3 & HK3 & HM3 & C5 & C27 & Hfr3).
  rewrite !Z.add_0_r in HM3. rewrite Z.add_0_l in C5.
  destruct (do3_tail SV m3 _ (f_dist f) (f_out f) (3 * Z.of_nat k) (f_len f mod 3) R3 HK3 HM3 ltac:(via1 Hfr3 H22) ltac:(via1 Hfr3 H29) C5 C27
              ltac:(lia) Hdist Hdf ltac:(lia) ltac:(lia))
    as (R4 & m4 & Hms4 & HK4 & HM4 & D22 & Hfr4).
  set (f1 := fset_len (cpn X (Z.to_nat (3 * (f_len f / 3))) f0) (f_len f mod 3)).
  destruct (fset_len_fields (cpn X (Z.to_nat (3 * (f_len f / 3))) f0) (f_len f mod 3)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  fold f1 in E1, E2, E3, E4, E5, E6, E7, E8.
  rewrite cpn_ob, F2, F1, F3 in E1. rewrite cpn_from, F2, fr_add_out in E2. rewrite cpn_out, F3 in E3.
  rewrite cpn_in, F5 in E5. rewrite cpn_hold, F6 in E6. rewrite cpn_bits, F7 in E7. rewrite cpn_dist, F8 in E8.
  replace (Z.to_nat (3 * (f_len f / 3))) with (3 * k)%nat in E1, E2, E3 by lia.
  replace (Z.of_nat (3 * k)) with (3 * Z.of_nat k) in E2, E3 by lia.
  rewrite copy_tail_cpn by (rewrite E4; lia). rewrite E4.
  rewrite cpn_ob, cpn_out, cpn_in, cpn_hold, cpn_bits, cpn_dist, E1, E2, E3, E5, E6, E7, E8. cbn [x_window ffx_of].
  exists R4, m4. split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HK4|].
  split; [replace (f_out f - f_dist f + 3 * Z.of_nat k) with (f_out f + 3 * Z.of_nat k - f_dist f) by lia; exact HM4|].
  split; [rewrite D22; f_equal; lia|].
  split; [fr_chain2 Hfr4 Hfr3|]. repeat split; lia.
Qed.
End Walk.
End FXG.
