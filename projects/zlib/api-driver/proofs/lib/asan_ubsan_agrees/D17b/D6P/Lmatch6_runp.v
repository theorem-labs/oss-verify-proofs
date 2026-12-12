(*                    (P deflate kit (0)): the P twin of                 on the dsl plain image.                   (tablify value mode
   against src/d6p/AddrEP.v = AddrP names with efl values) +                (6 -> 6p names, s6_segs -> DPImg.psegs,
   DS6 -> DP/Zd/DS6p). D6S's code IS the dsl-P code modulo relocation, so the statements and proofs are D6S's. NEW.
                      (                  , the P twin of          's lm6u1): prev_length 0 .. 258 with 1 <= strstart,
   1 <= cur in the body, and a shifted chain of 0 (x28 = szwrap 32 of the count, wrap32 (chain - 1) under lm_fuel). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Lmatch6_runp () := KReplay.lz_vm "#$?tC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3D6P<Lmatch6_runp5svals00C<!s}p3FXG4Walk4LINV!t'{5sv_ok!vp25Logic2eq00C8!tFZ8PropExec4getrK!xDD!yY>1Z!yR/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zwC!yS[8ZlibSpec6zmodel<DeflateState<ds_lookaheadC56Stdlib6ZArith6BinInt1Z3sub!wq83and00!s^<2le!v|@1!v=_6MemRel9!s7$_out!zi{2LF!tvf4cellC!~``2DP5DPImg5psegs!wu=addK!#4Z:3nat!{=4!sE21C!#4Xp2v8!sxt9!sxr3v18!syu!ttu20!syu1!syu2!|Af6mappedC;!|Cb2Zd4DS6p9ds6p_SIZEC!#4{7notK!#=yB2!#:Q9x00I!#:QZ6CatSim6msteps!#;Bgmkst!xCe6Segs6p7s6p_rom!#A6;4bool!#8V=3leb!x~_9!#;P$Tac6reg_in!wm<4lis!#55>!sF%1K!u@A2!#:p=t!u\=powC4!sC1:!s,%_dec;Z_lt_le_dec!vh26Specif7sum!vh%!tn,5Lists7ListDef6Forall02I!|l_!vl%8sidecond00C!stgc_denot!xVi3mk!}[3!#:B,app!t5jF0'K!vio5K!#Cwh4expr02!tjp!{\C1K!#Nz?5Instr;branch_!ude!tn46!#9%e<cell_read_at!#8478eq_ind_r!}~<>pow_pos_nonneg!#8?7!#Ix$!#5H<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!ud$!#Pp=!#4f$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!zj%!tXK!sQ77EnvRing5PE!|V%!stC3Op2!|/?!u'$1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#Po72eq!t<8!sr-=!sr0C!xi<4fin!#O@<6modulo!#:r<mul!sc=of_na!#;W<9mod_small!z:F8!sJF5!xYE1!xYI3!sMI!t?F7!#C4d3rdn!#V#jed!#FAC1!#`2:?!s<26BvBase=bytes_le_to_Z!x\<4land!#Xa@;bv_unsign!tu/!#Uo53!#=uh9symex_ret!#B/B1!#A9e9scs!#A:n=!tj%_of_rev!#3-73and!u2a!t=,7pins!#_z4!#5[,prod00I!#@pn0K!t<A1!~tF3!}[E4!|mkvv!w3i8vb_goals!w4<3nat!#Hh`!u--3vf!y<j8f!u/&!z3jrg!su$!#L>e6region00K!srm!#?BE3!#3@e7flat_ok!#L`<snd!t6f6sok!t5@fs!#4ji8!xF&!y=j;!#7o$sound!#fez3lmX!t|i6RFresh!zFf9sym_state01!#Pho3!stp1!}ugsentry!#9V`!vU5!#X&f3run!{-j!uZ$!ti%!}<<6length!#yB=N00!#BG@5bv_eq!#4Hfregs_ok!#4'g_reg!#9-jchanged!stjsr_pins!u\f5sr_i!#7Rginv!w?i4s_pc!snf9mem!#F^d!vF+_log!#Z@76!#Z@$C!#4Pizw_u!#Sk9x01!#[j;tra!y#h6sr_getC3!}f%7tactics<f_equal_help!#Mj;8leb_sp!#gW3!#33+8BoolSpec!#[cA3!sD@!#DKi:!#kd$_sub!#Rt[7CatExec6wbytes!#QbRZ_to_le_!sc%!$%jw>ds_match_star!{sa!#c<$@!s7$_out_!ul&!sze>!sz,refl!wVdD!#:4$_!w#1!tve;sub_frang!suh@!su-_here!szgcell_write_other!#z0k@ds6p!yc/!#yT8or!#f=G!#j_f?!ub-sam!v]g=!#}]$!{A'!zG\StoreOk<!sn%_grows!$9U{m_pro".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Record svals : Type := SV { v8 : Z; v9 : Z; v18 : Z; v19 : Z; v20 : Z; v21 : Z; v22 : Z }.

(* [comment removed for export] *)
Lemma mod64_neg_small : forall d, - 2 ^ 64 <= d < 0 -> d mod 2 ^ 64 = d + 2 ^ 64.
Proof using .
  intros d Hd. replace d with ((d + 2 ^ 64) + (-1) * 2 ^ 64) at 1 by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

(* [comment removed for export] *)
Lemma lm_limit_eq : forall st ws, 0 <= st < 2 ^ 31 -> 262 <= ws < 2 ^ 31 ->
  Z.land (szwrap 32 ((if st <? (szwrap 32 (st - ws + 262)) mod 2 ^ 64 then 1 else 0) + -1))
         (szwrap 32 (st - ws + 262))
  = (if ws - 262 <? st then st - (ws - 262) else 0).
Proof using .
  intros st ws Hst Hws.
  rewrite (szwrap32_small (st - ws + 262)) by lia.
  destruct (Z.ltb_spec (ws - 262) st) as [C|C].
  - rewrite (Z.mod_small (st - ws + 262)) by lia.
    destruct (Z.ltb_spec st (st - ws + 262)); [lia|].
    rewrite szwrap32_small by lia. rewrite Z.land_m1_l. lia.
  - destruct (Z.eq_dec (st - ws + 262) 0) as [E|E].
    + rewrite E. apply Z.land_0_r.
    + rewrite mod64_neg_small by lia.
      destruct (Z.ltb_spec st (st - ws + 262 + 2 ^ 64)); [|lia].
      rewrite szwrap32_small by lia. apply Z.land_0_l.
Qed.

(* [comment removed for export] *)
Lemma lm_chain_eq : forall mc pl good, 0 <= mc < 2 ^ 31 ->
  zaluw ALU_SRL mc (Z.lxor (if pl <? good then 1 else 0) 1 * 2 ^ 1)
  = (if good <=? pl then Z.shiftr mc 2 else mc).
Proof using .
  intros mc pl good Hmc.
  destruct (Z.ltb_spec pl good); destruct (Z.leb_spec good pl); try lia.
  - change (Z.lxor 1 1 * 2 ^ 1) with 0. rewrite zaluw_srl_small by lia. apply Z.div_1_r.
  - change (Z.lxor 0 1 * 2 ^ 1) with 2. rewrite zaluw_srl_small by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma mod8_pos_ge : forall a, 0 < a -> a mod 8 = 0 -> 8 <= a.
Proof using . intros a Ha Hm. pose proof (Z.div_mod a 8 ltac:(lia)). assert (0 < a / 8) by lia. lia. Qed.

(* [comment removed for export] *)
End FXG.
Ltac zw_ifs :=
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b)
  | |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b)
  | |- context [if ?a =? ?b then _ else _] => destruct (Z.eqb_spec a b)
  end.
Ltac zw_solve := first [ reflexivity | assumption | f_equal; first [lia | zw_ifs; lia] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
(* [comment removed for export] *)
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).

Hypothesis Hret : ret_ok ra.
Hypothesis Hsc : ds6p_scalars mem S p ds.
Hypothesis Hwin : ds6p_windowA mem p ds.
Hypothesis Hprev : ds6p_prevA mem p ds.
Hypothesis Hwb : forall i, 0 <= i < WL -> 0 <= arr_get w i < 256.
Hypothesis Hpb : forall i, 0 <= i < PL -> 0 <= arr_get pv i < 65536.
(* [comment removed for export] *)
Hypothesis HS : 0 <= S /\ S + ds6p_SIZE <= 2 ^ 63.
Hypothesis HW : 0 <= W /\ W + WL <= 2 ^ 63.
Hypothesis HPV : 0 <= PV /\ PV + 2 * PL <= 2 ^ 63.
Hypothesis Hsp : 64 <= sp /\ sp <= 2 ^ 63.
Hypothesis Hdisj_spS : sp <= S \/ S + ds6p_SIZE <= sp - 64.
Hypothesis Hdisj_spW : sp <= W \/ W + WL <= sp - 64.
Hypothesis Hdisj_spP : sp <= PV \/ PV + 2 * PL <= sp - 64.
Hypothesis Hdisj_SW : S + ds6p_SIZE <= W \/ W + WL <= S.
Hypothesis Hdisj_SP : S + ds6p_SIZE <= PV \/ PV + 2 * PL <= S.
Hypothesis Hmap_sp : mapped mem (sp - 64) 64.
Hypothesis Hmap_S : mapped mem S ds6p_SIZE.
(* [comment removed for export] *)
Hypothesis Hstr : 0 <= strstart /\ strstart + 258 < WL /\ WL <= 2 ^ 31.
Hypothesis Hwm : 0 <= ds_w_mask ds < PL /\ PL <= 2 ^ 31.
Hypothesis Hpl : 0 <= ds_prev_length ds <= 258.
Hypothesis Hnice : 0 <= ds_nice_match ds <= 258.
Hypothesis Hlook : 0 <= ds_lookahead ds < 2 ^ 31.
Hypothesis Hgood : 0 <= ds_good_match ds < 2 ^ 31.
Hypothesis Hchain : 0 <= ds_max_chain_length ds < 2 ^ 31.
Hypothesis Hwsz : 262 <= ds_w_size ds < 2 ^ 31.

(* [comment removed for export] *)
Definition LF : franges := [(sp - 64, 64); (S + 176, 4)].

(* [comment removed for export] *)
Definition LINV (m : word -> option byte) (ms : Z) (sv : svals) : Prop :=
  agree_out LF mem m
  /\ cell DPImg.psegs m (S + 176) 4 ms
  /\ cell DPImg.psegs m (sp - 64 + 56) 8 (v8 sv)
  /\ cell DPImg.psegs m (sp - 64 + 48) 8 (v9 sv)
  /\ cell DPImg.psegs m (sp - 64 + 40) 8 (v18 sv)
  /\ cell DPImg.psegs m (sp - 64 + 32) 8 (v19 sv)
  /\ cell DPImg.psegs m (sp - 64 + 24) 8 (v20 sv)
  /\ cell DPImg.psegs m (sp - 64 + 16) 8 (v21 sv)
  /\ cell DPImg.psegs m (sp - 64 + 8) 8 (v22 sv)
  /\ mapped m (sp - 64) 64 /\ mapped m S ds6p_SIZE
  /\ (forall x, mem x <> None -> m x <> None).

Lemma LINV_win : forall m ms sv, LINV m ms sv -> cells DPImg.psegs m W 1 1 WL (wb w).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hwb Hwin.
  intros m ms sv (Hag & _).
  assert (H0 : cells DPImg.psegs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  refine (cells_agree_out DPImg.psegs LF mem m W 1 1 WL (wb w) Hag _ _ _ _ H0); try lia.
  unfold LF. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6p_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

Lemma LINV_prev : forall m ms sv, LINV m ms sv -> cells DPImg.psegs m PV 2 2 PL (pb pv).
Proof using HPV Hchain Hdisj_SP Hdisj_spP Hgood Hlook Hpb Hprev.
  intros m ms sv (Hag & _).
  assert (H0 : cells DPImg.psegs mem PV 2 2 PL (pb pv)).
  { intros i Hi. unfold pb. rewrite Z.mod_small by (apply Hpb; lia). exact (Hprev i Hi). }
  refine (cells_agree_out DPImg.psegs LF mem m PV 2 2 PL (pb pv) Hag _ _ _ _ H0); try lia.
  unfold LF. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6p_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

(* [comment removed for export] *)
Lemma LINV_write_ms : forall m ms sv v,
  LINV m ms sv -> LINV (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) v sv.
Proof using HS Hchain Hdisj_spS Hgood Hlook Hsp.
  intros m ms sv v (Hag & Hms & H8 & H9 & H18 & H19 & H20 & H21 & H22 & Hm1 & Hm2 & Hgr). unfold LINV.
  unfold ds6p_SIZE in *.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]].
  - apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [exact Hag|].
    unfold LF. apply sub_franges_later. apply sub_franges_here; cbn; lia.
  - apply cell_write_same; cbn; lia.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact H8.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact H9.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact H18.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact H19.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact H20.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact H21.
  - apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia). exact H22.
  - apply mapped_wbytes. exact Hm1.
  - apply mapped_wbytes. exact Hm2.
  - intros x Hx. apply wbytes_grows. exact (Hgr x Hx).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.

Let wb_eqI : forall i j, arr_get w i = arr_get w j -> wb w i = wb w j := wb_eqI w.
Let wb_neI : forall i j, 0 <= i < WL -> 0 <= j < WL -> arr_get w i <> arr_get w j -> wb w i <> wb w j
  := wb_neI w Hwb.
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> pb pv i = arr_get pv i := pb_get pv Hpb.

Definition L_PRO : Z := AddrP.f_longest_match.
(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)Definition L_EXIT : Z := (addr! (AddrP.f_longest_match + 0x220)).

(* [comment removed for export] *)
Definition lmX : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrP.f_longest_match + 0x94)); (addr! (AddrP.f_longest_match + 0xcc)); (addr! (AddrP.f_longest_match + 0x1e4)); (addr! (AddrP.f_longest_match + 0x204)); (addr! (AddrP.f_longest_match + 0x220))]
      [AV (EAdd (EVar 36) (EVar 33)) 0 1 0 (EVar 33);
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (EVar 34)) 0 1 0 (EAdd (EVar 33) (EVar 34));
       AV (EAdd (EVar 36) (EVar 37)) 0 1 0 (EVar 37);
       AV (EAdd (EAdd (EVar 36) (EVar 37)) (EVar 46)) 0 1 0 (EAdd (EVar 37) (EVar 46));
       AV (EAdd (EAdd (EVar 36) (EVar 37)) (EVar 34)) 0 1 0 (EAdd (EVar 37) (EVar 34));
       AV (EAdd (EVar 40) (EShl (EAnd (EVar 33) (EVar 41)) 1)) 0 2 1 (EAnd (EVar 33) (EVar 41))].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* [comment removed for export] *)
Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
Local Ltac via2 Hb Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Hb r eq_refl), (Ha r eq_refl); exact H end.
Local Ltac via3 Hc Hb Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Hc r eq_refl), (Hb r eq_refl), (Ha r eq_refl); exact H end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition m_pro (sv : svals) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes mem
    (zw (sp + -8)) (Z_to_le_bytes 8 (v8 sv)))
    (zw (sp + -16)) (Z_to_le_bytes 8 (v9 sv)))
    (zw (sp + -24)) (Z_to_le_bytes 8 (v18 sv)))
    (zw (sp + -32)) (Z_to_le_bytes 8 (v19 sv)))
    (zw (sp + -40)) (Z_to_le_bytes 8 (v20 sv)))
    (zw (sp + -48)) (Z_to_le_bytes 8 (v21 sv)))
    (zw (sp + -56)) (Z_to_le_bytes 8 (v22 sv)).

Definition sv_of (regs : bvmap 5 word) : svals :=
  SV (bv_unsigned (getr regs 8)) (bv_unsigned (getr regs 9)) (bv_unsigned (getr regs 18))
     (bv_unsigned (getr regs 19)) (bv_unsigned (getr regs 20)) (bv_unsigned (getr regs 21))
     (bv_unsigned (getr regs 22)).

Definition pro_clob : list reg := [2; 5; 6; 7; 8; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Local Ltac prun dirs cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6p_rom] =>
  symex DPImg.psegs lmX 40%nat dirs
    [RVal (EVar 47); RVal (EVar 36); RVal (EVar 48); RVal (EVar 37); RVal (EVar 44); RVal (EVar 34);
     RVal (EVar 35); RVal (EVar 43); RVal (EVar 41); RVal (EVar 40)]
    [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
     (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
    NoRegions
    [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
     ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0'
    (mkst regs ((waddr! AddrP.f_longest_match) : word) m s6p_rom) R HR Hfr Hms;
  first
    [ unfold F1; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
    | exists R; split; [exact Hms|];
      repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ =>
          split; [ symex_reg HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?lm_limit_eq, ?lm_chain_eq by lia; rewrite ?wb_get by lia; zw_solve |]
      end;
      fr_weak Hfr ]
  end.

Lemma prologue_step : forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let nice := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds in
  let limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0 in
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_longest_match) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_longest_match + 0x94)) : word) (m_pro (sv_of regs)) s6p_rom)
    /\ getr R 12 = zw pl /\ getr R 13 = zw (ds_lookahead ds) /\ getr R 14 = zw W
    /\ getr R 15 = zw (W + strstart) /\ getr R 16 = zw nice /\ getr R 17 = zw limit
    /\ getr R 5 = zw (ds_w_mask ds) /\ getr R 6 = zw PV /\ getr R 7 = zw (W + strstart + 258)
    /\ getr R 28 = zw chain /\ getr R 29 = zw (W + 5) /\ getr R 30 = zw 250
    /\ getr R 31 = zw (arr_get w (strstart + pl - 1)) /\ getr R 8 = zw (arr_get w (strstart + pl))
    /\ getr R 2 = zw (sp - 64)
    /\ (forall r : reg, reg_in r pro_clob = false -> getr R r = getr regs r).
Proof using HPV HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hmap_sp Hnice Hpl Hsc Hsp Hstr Hwin Hwm Hwsz wb_get.
  intros regs cur H10 H11 H2 Hcur Hst1.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  assert (Hcw : cells DPImg.psegs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  pose proof (ds6p_max_chain_length _ _ _ _ Hsc) as F1_. pose proof (ds6p_window _ _ _ _ Hsc) as F2_.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as F3_. pose proof (ds6p_prev_length _ _ _ _ Hsc) as F4_.
  pose proof (ds6p_nice_match _ _ _ _ Hsc) as F5_. pose proof (ds6p_w_size _ _ _ _ Hsc) as F6_.
  pose proof (ds6p_prev _ _ _ _ Hsc) as F7_. pose proof (ds6p_w_mask _ _ _ _ Hsc) as F8_.
  pose proof (ds6p_good_match _ _ _ _ Hsc) as F9_. pose proof (ds6p_lookahead _ _ _ _ Hsc) as F10_.
  pose proof Hmap_sp as Hm1. unfold mapped in Hm1. unfold ds6p_SIZE in *.
  cbn zeta.
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3].
  - prun [true] cur.
  - prun [false] cur.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac ltb_tf :=
  repeat (cbn [andb orb negb];
          match goal with
          | |- context [?a <? ?b] =>
              first [ rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia ]
          | |- context [?a <=? ?b] =>
              first [ rewrite (proj2 (Z.leb_le a b)) by lia | rewrite (proj2 (Z.leb_gt a b)) by lia ]
          | |- context [?a =? ?b] =>
              first [ rewrite (proj2 (Z.eqb_eq a b)) by lia | rewrite (proj2 (Z.eqb_neq a b)) by lia ]
          end);
  cbn [andb orb negb].

(* [comment removed for export] *)
Local Ltac sc_close :=
  unfold F1 in *; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia;
  first [ lia
        | (* [comment removed for export] *)
          lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw (?P + ?i * 2 ^ 1)) 2%nat = Some bs /\ bytes_le_to_Z bs = ?v =>
              match goal with
              | H : cells sg m P 2 2%nat ?len ?f |- _ =>
                  eapply (u16_read_at sg m P len f i _ v H);
                  [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              end
          end
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

Local Ltac lrun dirs cur best se se1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6p_rom] =>
  symex DPImg.psegs lmX 30%nat dirs NoReads
    [(11, EVar 33); (12, EVar 34); (14, EVar 36); (15, EAdd (EVar 36) (EVar 37));
     (8, EVar 38); (31, EVar 39); (29, EAdd (EVar 36) (ELit 5))]
    [(33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 256); (39%nat, 256)]
    NoRegions
    [0; cur; best; 0; W; strstart; se; se1] NoVals F1 F0'
    (mkst regs ((waddr! (AddrP.f_longest_match + 0x94)) : word) m s6p_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (18%bv : reg) as A; symex_reg HR (9%bv : reg) as B;
                       split; [rewrite A; zw_solve | rewrite B; zw_solve] ] |];
      fr_weak Hfr ]
  end.

Lemma body_step : forall regs m ms sv cur best se se1,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 14 = zw W ->
  getr regs 15 = zw (W + strstart) -> getr regs 8 = zw se -> getr regs 31 = zw se1 -> getr regs 29 = zw (W + 5) ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  let rej := negb (arr_get w (cur + best) =? se)
             || negb (arr_get w (cur + best - 1) =? se1)
             || negb (arr_get w cur =? arr_get w strstart)
             || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1)) in
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0x94)) : word) m s6p_rom)
          (mkst R (if rej then ((waddr! (AddrP.f_longest_match + 0x204)) : word) else ((waddr! (AddrP.f_longest_match + 0xcc)) : word)) m s6p_rom)
    /\ (rej = false -> getr R 18 = zw 0 /\ getr R 9 = zw (W + cur + 5))
    /\ (forall r : reg, reg_in r [9; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hsp Hstr Hwin Hwm wb_get.
  intros regs m ms sv cur best se se1 HI H11 H12 H14 H15 H8 H31 H29 Hcur Hbest Hse Hse1.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  unfold ds6p_SIZE in *.
  pose proof (wb_get (cur + best) ltac:(lia)) as E1.
  pose proof (wb_get (cur + best + -1) ltac:(lia)) as E2. replace (cur + best + -1) with (cur + best - 1) in E2 at 2 by lia.
  pose proof (wb_get cur ltac:(lia)) as E3. pose proof (wb_get strstart ltac:(lia)) as E4.
  pose proof (wb_get (cur + 1) ltac:(lia)) as E5. pose proof (wb_get (strstart + 1) ltac:(lia)) as E6.
  cbn zeta.
  destruct (Z.eqb_spec (arr_get w (cur + best)) se) as [C1|C1]; cbn [negb orb].
  2: { lrun [true] cur best se se1. }
  destruct (Z.eqb_spec (arr_get w (cur + best - 1)) se1) as [C2|C2]; cbn [negb orb].
  2: { lrun [false; true] cur best se se1. }
  destruct (Z.eqb_spec (arr_get w cur) (arr_get w strstart)) as [C3|C3]; cbn [negb orb].
  2: { lrun [false; false; true] cur best se se1. }
  destruct (Z.eqb_spec (arr_get w (cur + 1)) (arr_get w (strstart + 1))) as [C4|C4]; cbn [negb orb].
  2: { lrun [false; false; false; true] cur best se se1. }
  lrun [false; false; false; false] cur best se se1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lmC : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrP.f_longest_match + 0x94)); (addr! (AddrP.f_longest_match + 0xcc)); (addr! (AddrP.f_longest_match + 0x1e4)); (addr! (AddrP.f_longest_match + 0x204)); (addr! (AddrP.f_longest_match + 0x220))]
      [AV (EAdd (EAdd (EVar 32) (EVar 33)) (EVar 35)) 0 1 0 (EAdd (EVar 33) (EVar 35));
       AV (EAdd (EAdd (EVar 32) (EVar 34)) (EVar 35)) 0 1 0 (EAdd (EVar 34) (EVar 35))].

Local Ltac norm_idx :=
  repeat match goal with
  | |- context [?x + Zpos ?a + Zpos ?b] =>
      let c := eval vm_compute in (Zpos a + Zpos b) in
      replace (x + Zpos a + Zpos b) with (x + c) by lia
  end.

Local Ltac crun dirs k cur best :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A9 := fresh "A9" in let A18 := fresh "A18" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6p_rom] =>
  symex DPImg.psegs lmC 60%nat dirs NoReads
     [(15, EAdd (EVar 32) (EVar 33)); (9, EAdd (EAdd (EVar 32) (EVar 34)) (ELit 5)); (18, EVar 35);
      (7, EAdd (EAdd (EVar 32) (EVar 33)) (ELit 258)); (12, EVar 36); (30, ELit 250)]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 259)] NoRegions
     [W; strstart; cur; k; best] NoVals F1 F0' (mkst regs ((waddr! (AddrP.f_longest_match + 0xcc)) : word) m s6p_rom) R HR Hfr Hms;
  first
    [ sc_close
    | symex_reg HR (9%bv : reg) as A9; symex_reg HR (18%bv : reg) as A18;
      eexists R, _, _, _; split; [reflexivity|]; ltb_tf;
      split; [exact Hms|];
      split; [first [intros; discriminate | intros _; split; [rewrite A18; zw_solve | rewrite A9; zw_solve]] |];
      split; [first [intros; discriminate
                    | intros _; split; [rewrite A9; rewrite ?szwrap32_small by lia; zw_solve | rewrite A18; zw_solve]] |];
      fr_weak Hfr ]
  end.

Lemma cmp_round : forall regs m ms sv k cur best,
  LINV m ms sv ->
  getr regs 15 = zw (W + strstart) -> getr regs 9 = zw (W + cur + 5) -> getr regs 18 = zw k ->
  getr regs 7 = zw (W + strstart + 258) -> getr regs 12 = zw best -> getr regs 30 = zw 250 ->
  0 <= k <= 248 -> 0 <= cur < strstart -> 0 <= best <= 258 ->
  exists R sc' mt' (ok : bool),
    lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0xcc)) : word) m s6p_rom)
              (mkst R (if ok && (sc' <? strend) then ((waddr! (AddrP.f_longest_match + 0xcc)) : word)
                       else if best <? sc' - strstart then ((waddr! (AddrP.f_longest_match + 0x1e4)) : word) else ((waddr! (AddrP.f_longest_match + 0x204)) : word)) m s6p_rom)
    /\ (ok && (sc' <? strend) = true -> getr R 18 = zw (k + 8) /\ getr R 9 = zw (W + cur + 5))
    /\ (ok && (sc' <? strend) = false -> getr R 9 = zw (sc' - strstart) /\ getr R 18 = zw (sc' - strstart - 258))
    /\ (forall r : reg, reg_in r [9; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  intros regs m ms sv k cur best HI H15 H9 H18 H7 H12 H30 Hk Hcur Hbest.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  (* [comment removed for export] *)
  clear HI pb_get Hsc Hwin Hprev Hpb HS HPV Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { pose proof (wb_neI (strstart + k + 3) (cur + k + 3) ltac:(lia) ltac:(lia) N1) as Nw1.
       destruct (Z_lt_le_dec best (k + 3)); [crun [true; true] k cur best | crun [true; false] k cur best]. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { pose proof (wb_neI (strstart + k + 4) (cur + k + 4) ltac:(lia) ltac:(lia) N2) as Nw2.
       destruct (Z_lt_le_dec best (k + 4)); [crun [false; true; true] k cur best | crun [false; true; false] k cur best]. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { pose proof (wb_neI (strstart + k + 5) (cur + k + 5) ltac:(lia) ltac:(lia) N3) as Nw3.
       destruct (Z_lt_le_dec best (k + 5)); [crun [false; false; true; true] k cur best | crun [false; false; true; false] k cur best]. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { pose proof (wb_neI (strstart + k + 6) (cur + k + 6) ltac:(lia) ltac:(lia) N4) as Nw4.
       destruct (Z_lt_le_dec best (k + 6));
       [crun [false; false; false; true; true] k cur best | crun [false; false; false; true; false] k cur best]. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { pose proof (wb_neI (strstart + k + 7) (cur + k + 7) ltac:(lia) ltac:(lia) N5) as Nw5.
       destruct (Z_lt_le_dec best (k + 7));
       [crun [false; false; false; false; true; true] k cur best | crun [false; false; false; false; true; false] k cur best]. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { pose proof (wb_neI (strstart + k + 8) (cur + k + 8) ltac:(lia) ltac:(lia) N6) as Nw6.
       destruct (Z_lt_le_dec best (k + 8));
       [crun [false; false; false; false; false; true; true] k cur best
       |crun [false; false; false; false; false; true; false] k cur best]. }
  pose proof (wb_eqI _ _ E6) as Ew6.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { pose proof (wb_neI (strstart + k + 9) (cur + k + 9) ltac:(lia) ltac:(lia) N7) as Nw7.
       (* [comment removed for export] *)
       destruct (Z_lt_le_dec best (k + 9));
       [crun [false; false; false; false; false; false; true; false] k cur best
       |crun [false; false; false; false; false; false; true; true] k cur best]. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [E8|N8].
  2: { pose proof (wb_neI (strstart + k + 10) (cur + k + 10) ltac:(lia) ltac:(lia) N8) as Nw8.
       destruct (Z_lt_le_dec best (k + 10));
       [crun [false; false; false; false; false; false; false; true; true] k cur best
       |crun [false; false; false; false; false; false; false; true; false] k cur best]. }
  pose proof (wb_eqI _ _ E8) as Ew8.
  destruct (Z_lt_le_dec (k + 10) 258) as [L|L].
  - crun [false; false; false; false; false; false; false; false; true] k cur best.
  - destruct (Z_lt_le_dec best (k + 10));
    [crun [false; false; false; false; false; false; false; false; false; true] k cur best
    |crun [false; false; false; false; false; false; false; false; false; false] k cur best].
Qed.


(* [comment removed for export] *)
Lemma cmp_loop : forall n regs m ms sv k cur best,
  LINV m ms sv ->
  getr regs 15 = zw (W + strstart) -> getr regs 9 = zw (W + cur + 5) -> getr regs 18 = zw k ->
  getr regs 7 = zw (W + strstart + 258) -> getr regs 12 = zw best -> getr regs 30 = zw 250 ->
  0 <= k <= 248 -> (256 - k) mod 8 = 0 -> 256 - k <= 8 * Z.of_nat n -> 0 <= cur < strstart -> 0 <= best <= 258 ->
  let len := lm_cmp_loop n w (strstart + k + 2) (cur + k + 2) strend - strstart in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0xcc)) : word) m s6p_rom)
              (mkst R (if best <? len then ((waddr! (AddrP.f_longest_match + 0x1e4)) : word) else ((waddr! (AddrP.f_longest_match + 0x204)) : word)) m s6p_rom)
    /\ getr R 9 = zw len /\ getr R 18 = zw (len - 258)
    /\ (forall r : reg, reg_in r [9; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  induction n as [|n IH]; intros regs m ms sv k cur best HI H15 H9 H18 H7 H12 H30 Hk Hmod Hfuel Hcur Hbest; [lia|].
  destruct (cmp_round regs m ms sv k cur best HI H15 H9 H18 H7 H12 H30 Hk Hcur Hbest)
    as (R1 & sc' & mt' & ok & Hck & Hms1 & HC & HX & Hfr1).
  pose proof (lm_cmpk_bound _ _ _ _ _ _ _ Hck) as Hb. change (Z.of_nat 8) with 8 in Hb.
  cbn zeta. cbn [lm_cmp_loop]. rewrite Hck.
  destruct ok.
  - destruct (lm_cmpk_true _ _ _ _ _ _ Hck) as [-> ->]. change (Z.of_nat 8) with 8 in *.
    destruct (Z_lt_le_dec (strstart + k + 2 + 8) strend) as [L|L].
    + (* [comment removed for export] *)
      rewrite (proj2 (Z.ltb_lt _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      destruct (HC eq_refl) as [A18 A9].
      assert (Hm8 : (256 - k - 8) mod 8 = 0) by (rewrite Zminus_mod, Hmod; reflexivity).
      pose proof (mod8_pos_ge (256 - k - 8) ltac:(lia) Hm8) as Hk8.
      destruct (IH R1 m ms sv (k + 8) cur best HI ltac:(via1 Hfr1 H15) A9 A18 ltac:(via1 Hfr1 H7)
                  ltac:(via1 Hfr1 H12) ltac:(via1 Hfr1 H30) ltac:(lia)
                  ltac:(replace (256 - (k + 8)) with (256 - k - 8) by lia; exact Hm8)
                  ltac:(lia) Hcur Hbest)
        as (R2 & Hms2 & B9 & B18 & Hfr2).
      replace (strstart + (k + 8) + 2) with (strstart + k + 2 + 8) in * by lia.
      replace (cur + (k + 8) + 2) with (cur + k + 2 + 8) in * by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact B9|]. split; [exact B18|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + rewrite (proj2 (Z.ltb_ge _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      destruct (HX eq_refl) as [A9 A18].
      exists R1. split; [exact Hms1|]. split; [exact A9|]. split; [exact A18 | exact Hfr1].
  - cbn [andb] in Hms1, HX. destruct (HX eq_refl) as [A9 A18].
    exists R1. split; [exact Hms1|]. split; [exact A9|]. split; [exact A18 | exact Hfr1].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac nbrun dirs cur len nice :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6p_rom] =>
  symex DPImg.psegs lmX 30%nat dirs [RVal (EApp1 0 (EAdd (EAdd (EVar 37) (EVar 46)) (ELit (-1))))]
    [(10, EVar 32); (11, EVar 33); (9, EVar 46); (16, EVar 43); (18, EAdd (EVar 46) (ELit (-258)));
     (15, EAdd (EVar 36) (EVar 37))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (43%nat, 259); (46%nat, 259)]
    NoRegions
    [S; cur; 0; 0; W; strstart; 0; 0; 0; 0; 0; nice; 0; 0; len] NoVals F1 F0'
    (mkst regs ((waddr! (AddrP.f_longest_match + 0x1e4)) : word) m s6p_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      symex_reg HR (12%bv : reg) as A; split; [rewrite A; zw_solve|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (31%bv : reg) as B; symex_reg HR (8%bv : reg) as C;
                       unfold F1 in B, C; rewrite wb_get in B by lia; rewrite wb_get in C by lia;
                       split; [rewrite B; zw_solve | rewrite C; zw_solve] ] |];
      split; [ first [ intros; discriminate
                     | intros _; split; apply Hfr; reflexivity ] |];
      fr_weak Hfr ]
  end.

Lemma nb_step : forall regs m ms sv cur len nice,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 9 = zw len -> getr regs 16 = zw nice ->
  getr regs 18 = zw (len + -258) -> getr regs 15 = zw (W + strstart) ->
  0 <= cur < 2 ^ 31 -> 2 <= len <= 258 -> 0 <= nice <= 258 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0x1e4)) : word) m s6p_rom)
          (mkst R (if nice <=? len then ((waddr! (AddrP.f_longest_match + 0x220)) : word) else ((waddr! (AddrP.f_longest_match + 0x204)) : word))
                  (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) s6p_rom)
    /\ getr R 12 = zw len
    /\ (nice <=? len = false ->
        getr R 31 = zw (arr_get w (strstart + len - 1)) /\ getr R 8 = zw (arr_get w (strstart + len)))
    /\ (nice <=? len = true -> getr R 31 = getr regs 31 /\ getr R 8 = getr regs 8)
    /\ (forall r : reg, reg_in r [8; 12; 31]%bv = false -> getr R r = getr regs r).
Proof using HS HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hsp Hstr Hwin wb_get.
  intros regs m ms sv cur len nice HI H10 H11 H9 H16 H18 H15 Hcur Hlen Hnice0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  destruct HI as (Hag & Hms0 & _ & _ & _ & _ & _ & _ & _ & Hm1 & Hm2 & Hgr). unfold mapped in Hm1, Hm2.
  clear pb_get Hsc Hwin Hprev Hpb HPV Hdisj_spW Hdisj_spP Hdisj_SP Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  unfold ds6p_SIZE in *.
  destruct (Z.leb_spec nice len) as [C1|C1].
  - nbrun [true] cur len nice.
  - nbrun [false] cur len nice.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* the chain counter: x28 holds szwrap 32 of the 32-bit count; addw -1 is wrap32 (count - 1) (         's lm6u1) *)
Lemma lm_mod64_32 : forall a, (a mod 2 ^ 64) mod 2 ^ 32 = a mod 2 ^ 32.
Proof using Hchain Hgood Hlook.
  intros a. rewrite (Z.mod_eq a (2 ^ 64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64)) with (a + (- (2 ^ 32 * (a / 2 ^ 64))) * 2 ^ 32) by lia.
  apply Z_mod_plus_full.
Qed.

Lemma szw32_dec : forall c, szwrap 32 (szwrap 32 c mod 2 ^ 64 + -1) = szwrap 32 (wrap32 (c - 1)).
Proof using Hchain Hgood Hlook.
  intros c.
  rewrite <- (szwrap_mod 32 (szwrap 32 c mod 2 ^ 64 + -1)) by lia.
  rewrite <- (szwrap_mod 32 (wrap32 (c - 1))) by lia. f_equal.
  rewrite wrap32_mod, Z.mod_mod by lia.
  rewrite Z.add_mod by lia. rewrite lm_mod64_32, szwrap32_mod. rewrite <- Z.add_mod by lia.
  first [reflexivity | f_equal; lia].
Qed.

Lemma szw32_zero : forall d, 0 <= d < 2 ^ 32 ->
  (d = 0 -> szwrap 32 d mod 2 ^ 64 = 0 /\ szwrap 32 d = 0) /\
  (d <> 0 -> szwrap 32 d mod 2 ^ 64 <> 0 /\ szwrap 32 d <> 0).
Proof using Hchain Hgood Hlook.
  intros d Hd. split; intros Hz.
  - subst d. split; reflexivity.
  - destruct (Z_lt_le_dec d (2 ^ 31)) as [Hl|Hl].
    + rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. lia.
    + assert (E : szwrap 32 d = d - 2 ^ 32).
      { rewrite <- (szwrap32_small (d - 2 ^ 32)) by lia.
        rewrite <- (szwrap_mod 32 d) by lia. rewrite <- (szwrap_mod 32 (d - 2 ^ 32)) by lia. f_equal.
        replace (d - 2 ^ 32) with (d + (-1) * 2 ^ 32) by lia. rewrite Z_mod_plus_full. reflexivity. }
      assert (E2 : (d - 2 ^ 32) mod 2 ^ 64 = d - 2 ^ 32 + 2 ^ 64).
      { replace (d - 2 ^ 32) with ((d - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) at 1 by lia.
        rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
      rewrite E, E2. lia.
Qed.

(* the walk's fuel: lm_fuel gives 2^32 trips for a 0 count, else the count *)
Lemma lm_fuel_ge : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat (lm_fuel c).
Proof using Hchain Hgood Hlook.
  intros c Hc. unfold lm_fuel. destruct (Z.eqb_spec c 0) as [E|E]; cbv beta iota.
  - rewrite positive_nat_Z. lia.
  - rewrite Z2Nat.id by lia. lia.
Qed.

Lemma lm_fuel_pos : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat 0 -> False.
Proof using Hchain Hgood Hlook. intros c Hc. destruct (Z.eqb_spec c 0); intros Hf; cbv beta iota in Hf; lia. Qed.

Lemma lm_fuel_next : forall c c' n, 0 <= c < 2 ^ 32 -> 1 <= c' -> c' = wrap32 (c - 1) ->
  (if c =? 0 then 4294967296 else c) <= Z.of_nat (Datatypes.S n) ->
  (if c' =? 0 then 4294967296 else c') <= Z.of_nat n.
Proof using Hchain Hgood Hlook.
  intros c c' n Hc H1 -> Hf. rewrite Nat2Z.inj_succ in Hf.
  assert (H : wrap32 (c - 1) <= Z.of_nat n).
  { rewrite wrap32_mod. revert Hf. destruct (Z.eqb_spec c 0) as [E|E]; intros Hf; cbv beta iota in Hf.
    - subst c. change ((0 - 1) mod 2 ^ 32) with 4294967295. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.eqb_spec (wrap32 (c - 1)) 0); [lia | exact H].
Qed.

Local Ltac nrun dirs cur chain limit Hpv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6p_rom] =>
  symex DPImg.psegs lmX 20%nat dirs NoReads
      [(11, EVar 33); (5, EVar 41); (6, EVar 40); (17, EVar 42); (28, EVar 35)]
      [(33%nat, 2 ^ 31); (35%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] NoRegions
      [0; cur; 0; szwrap 32 chain mod 2 ^ 64; 0; 0; 0; 0; PV; ds_w_mask ds; limit] NoVals F1 F0'
      (mkst regs ((waddr! (AddrP.f_longest_match + 0x204)) : word) m s6p_rom) R HR Hfr Hms;
  first [ unfold F1 in *; rewrite ?Hpv; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
        | sc_close
        | exists R; split; [exact Hms|];
          symex_reg HR (11%bv : reg) as A; unfold F1 in A; rewrite Hpv in A;
          symex_reg HR (28%bv : reg) as B;
          split; [exact A|]; split; [rewrite B; first [assumption | exact (zw_mod _)]|]; fr_weak Hfr ]
  end.

Lemma next_step : forall regs m ms sv cur chain limit,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 5 = zw (ds_w_mask ds) -> getr regs 6 = zw PV ->
  getr regs 17 = zw limit -> getr regs 28 = zw (szwrap 32 chain) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 ->
  let cur' := arr_get pv (Z.land cur (ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (wrap32 (chain - 1)) 0) in
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0x204)) : word) m s6p_rom)
              (mkst R (if cont then ((waddr! (AddrP.f_longest_match + 0x94)) : word) else ((waddr! (AddrP.f_longest_match + 0x220)) : word)) m s6p_rom)
    /\ getr R 11 = zw cur'
    /\ getr R 28 = zw (szwrap 32 (if limit <? cur' then wrap32 (chain - 1) else chain))
    /\ (forall r : reg, reg_in r [11; 28]%bv = false -> getr R r = getr regs r).
Proof using HPV Hchain Hdisj_SP Hdisj_spP Hgood Hlook Hprev Hwm pb_get.
  intros regs m ms sv cur chain limit HI H11 H5 H6 H17 H28 Hcur Hch Hlim.
  pose proof (LINV_prev m ms sv HI) as Hcp.
  pose proof (fun j (_ : 0 <= j < PL) => pb_range pv j) as Hpr.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hidx : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (pb_get (Z.land cur (ds_w_mask ds)) Hidx) as Hpv.
  pose proof (pb_range pv (Z.land cur (ds_w_mask ds))) as Hcr.
  assert (H28m : getr regs 28 = zw (szwrap 32 chain mod 2 ^ 64)) by (rewrite zw_mod; exact H28).
  pose proof (Z.mod_pos_bound (szwrap 32 chain) (2 ^ 64) ltac:(lia)) as Hvm.
  pose proof (szw32_zero (wrap32 (chain - 1)) (wrap32_range (chain - 1))) as Hsz.
  assert (Hdec64 : szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1) mod 2 ^ 64
                   = szwrap 32 (wrap32 (chain - 1)) mod 2 ^ 64) by (rewrite szw32_dec; reflexivity).
  assert (Hdec28 : zw (szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1)) = zw (szwrap 32 (wrap32 (chain - 1))))
    by (rewrite szw32_dec; reflexivity).
  clear HI Hsc Hwin Hprev HS HW Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP Hmap_sp Hmap_S
        Hpl Hnice Hlook Hgood Hchain Hwsz Hret Hstr.
  cbn zeta.
  destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [C1|C1]; cbn [andb negb].
  - destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [C2|C2].
    + nrun [false; false] cur chain limit Hpv.
    + nrun [false; true] cur chain limit Hpv.
  - nrun [true] cur chain limit Hpv.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition sv_ok (sv : svals) : Prop :=
  0 <= v8 sv < 2 ^ 64 /\ 0 <= v9 sv < 2 ^ 64 /\ 0 <= v18 sv < 2 ^ 64 /\ 0 <= v19 sv < 2 ^ 64
  /\ 0 <= v20 sv < 2 ^ 64 /\ 0 <= v21 sv < 2 ^ 64 /\ 0 <= v22 sv < 2 ^ 64.

Lemma sv_of_ok : forall regs, sv_ok (sv_of regs).
Proof using . intros regs. unfold sv_ok, sv_of; cbn [v8 v9 v18 v19 v20 v21 v22]. repeat split; apply u64_range. Qed.

Local Ltac erun dirs best sv H1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6p_rom] =>
  symex DPImg.psegs lmX 20%nat dirs [RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh]
    [(12, EVar 34); (13, EVar 44); (2, EVar 45)]
    [(34%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63)]
    NoRegions
    [0; 0; best; 0; 0; 0; 0; 0; 0; 0; 0; 0; ds_lookahead ds; sp - 64]
    [v8 sv; v9 sv; v18 sv; v19 sv; v20 sv; v21 sv; v22 sv] F1 F0'
    (mkst regs ((waddr! (AddrP.f_longest_match + 0x220)) : word) m s6p_rom) R HR Hfr Hms;
  first
  [ sc_close
  | exists R; rewrite H1 in Hms; split; [exact Hms|];
    repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ => split; [ symex_reg HR r as A; rewrite A; zw_solve |]
      end;
    fr_weak Hfr ]
  end.

Lemma exit_step : forall regs m ms sv best,
  LINV m ms sv -> sv_ok sv ->
  getr regs 12 = zw best -> getr regs 13 = zw (ds_lookahead ds) -> getr regs 2 = zw (sp - 64) ->
  getr regs 1 = ra -> 0 <= best <= 258 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0x220)) : word) m s6p_rom) (mkst R ra m s6p_rom)
    /\ getr R 10 = zw (if best <=? ds_lookahead ds then best else ds_lookahead ds)
    /\ getr R 8 = zw (v8 sv) /\ getr R 9 = zw (v9 sv) /\ getr R 18 = zw (v18 sv)
    /\ getr R 19 = zw (v19 sv) /\ getr R 20 = zw (v20 sv) /\ getr R 21 = zw (v21 sv)
    /\ getr R 22 = zw (v22 sv) /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r [2; 8; 9; 10; 12; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using Hlook Hret Hsp.
  ltac2:(KReplay.run1z (kr_t_Lmatch6_runp ()) [] "#+\Cp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1!tj%3nS1Bg004LQ!s-$5cf3f2f1O3g007@f2O1g008^S1C!sz%98S1Df6g00:?S1EQ!u+$:bS1F!tu'1!tx+GO1S1HO1S1Ig00;@S1Jg00;\S1KQ15Q1IO2dO3O2g00<?S1Lf2O1O3Q!t9$Q1Df7Q!t/$Q1F!s|$G!s|%MQ1JQ!sh&M!sh&Q1Lg00=IS1Np,2ds!sP%O!ss/8!ss-!vk,P!ss-P!ss0>lS1Qp,2sp!sY$!w$$RO2S1SO1S1T!t%/9!t%-3O1!sy-!s7%!s~&p,2ra!vw$?IS1Ug00?dS1Vg00@@S1Wf6O2Q1Vf6!tq'1!tD&X!ty%YO2O2Q!s^$@^S1Zg00AkS1[p,3memf:O3!sC%CFS1\g00DNS1]f:g00E[S1^p,1SQ!wl,!wr+4!t+%_O1!s$&2S1`g00F8S1aQ!s%'g00FWS1b!sS%cO1S1dO1S1ef9O5Q1UQ1\Q1]f:Q1^Q!t631!y&/f!t6'S1gO2S1hQ!t4-Q1eO1S1iO1S1jO1S1kO1S1lg00G6S1mf8O1!t<A!z'$n!t,%oO2S1pQ!se$HHS1q!seE2!v,$S1rO1S1!y[&tO2S1u!sm%IZS1v!sm?!}C$wO2S1x!sX%JmS1y!sX?nO1S1zO2S1{!sX%L@S1|!sX?!~T$}O2S1~!sX%MSS20!sX?8O1S21O2S22!sX%NfS23!sX+g00P9S24f:!sW$R!y_$Q24f:p,1Sg00QCS25O3!~_%RVS26!{b$A!z8&0O1g00RoS27Q1@O1S28O3O1S29Q!sP'f<f1O1Q!s?%!#4'$i201xpB1120O2!s$5g00SQS2:Q1>!s%$Ug00SkS2;Q1]g00U4S2<p,2fxf=!}4$<!{B4!z>2!s%/9!{S+!s$6S2=Q1JO3S2>f<g00V;S2?O5Q!t>'0!}~$f<Q2?O!v4$U!~h,0!~h-r!~h$O3S2@O2S2A!#3]$WLS2B!#6j$WlS2Cf9Q!#4b+2!s4/n010!s#$20000!#5p$!t962!t4'DO2S2EQ1LQ1mf:!uB$!tk=1Q17O1S2F!ts+GO2S2H!se$q!seD2Q2FO1!sb+IO2S2J!sb$v!tIF!sb0KO2S2L!sb$y!sbDs!s]+MO2S2N!s]$|!udGr!tA-OO2S2PQ1LQ20!sbD_!s]+QO2S2R!s]$3!s]AP!sX&SO2Q1Lp,2spO1O3S2TQ16Q15O1S2!s^$2Bg00XIS2Vf0g00YVS2WQ2UQ2SQ!s/&D!s/'G!s/'@!s/&!t:&I!t:&X!sF'I!s/'K!s/'M!s/'O!s/'Qg00Z6S2YQ2UO1O3!s$'S2Z!s3/[!}>$ZVS2\O3S2]!ua,2f1O2S2^Q1Df?f1O2O3!~5'11r!~5$1!~57i221RpB0122O2f6Q1ZQ!#:`'<!vm&\Q1]f=Q1`Q1ef<!#5'-=Q1hQ1lQ1mf;!#5E0=Q1p!s@$q!s@6u!s@$v!s@6x!s@$y!s@6{!s@$|!s@6~Q1lQ20!s@522!s@$3!s@,24f=!#6R1=p,1SQ!#6M%Q!#5y-?!#5y3!#5t<!tE,>!vF&=!tZ/>!vF,<!tt1>!vF,!s@5!vF'!s@5!vF'!s@5!vF'!s@5!vF'!s@4!vF+<!vF->!vF2>!vF<@!vFLQ!#95,Q2;Q1]!#7k'AQ2>f@Q!#8#6@!#8#32A!~S$BQ1BQ2Cf=!#7X/=!#7XH!#7@'>!#3?2!#6s'!s@5!#6Q&!s@5!#6/&!s@5!#5j&!s@5!#5H&!s@5!#5'&!s@-2TQ2UQ!~Q+!~H%C!~H/!~C=!~>+0!xb&@!zc&?!xw/A!zc,?!y91A!zc,!s@5!zc'!s@5!zc'!s@5!zc'!s@5!zc'!s@4!zc+?!zc-A!zc2A!zc<C!zcM!tC+B!v/,@!t]1B!v/,!s@5!v/'!s@5!v/'!s@5!v/'!s@5!v/'!s@4!v/+@!v/-B!v/2B!v/<D!v/J!}j>EQ2>fD!}j8D!}jCA!}j0A!}jRB!}j<B!}j<B!}j<B!}j<B!}j<B!}j<B!}jBG!}jZD!zL,B!xz1E!zL,C!s@4!zL'!s@5!zL'!s@5!zL'!s@5!zL'!s@4!zL+C!zL-E!zL2E!zL<G!zLK!tA+F!uk,D!t[1F!uk,!s@5!uk'!s@5!uk'!s@5!uk'!s@4!uk+D!uk-F!uk2F!uk<H!ukH!}7>IQ2>fH!}78H!}7CE!}70E!}7RF!}7<F!}7<F!}7<F!}7<F!}7<F!}7<F!}7BK!}7ZH!z0,F!xx1I!z0,G!s@4!z0'!s@5!z0'!s@5!z0'!s@4!z0+G!z0-I!z02I!z0<K!z0I!t?+J!uO,H!tY1J!uO,!s@5!uO'!s@5!uO'!s@4!uO+H!uO-J!uO2J!uO<L!uOF!|W>MQ2>fL!|W8L!|WCI!|W0I!|WRJ!|W<J!|W<J!|W<J!|W<J!|W<J!|W<J!|WBO!|WZL!yl,J!xv1M!yl,K!s@4!yl'!s@5!yl'!s@4!yl+K!yl-M!yl2M!yl<O!ylG!t=+N!u3,L!tW1N!u3,!s@5!u3'!s@4!u3+L!u3-N!u32N!u3<P!u3D!{w>QQ2>fP!{w8P!{wCM!{w0M!{wRN!{w<N!{w<N!{w<N!{w<N!{w<N!{w<N!{wBS!{wZP!yP,N!xt1Q!yP,O!s@4!yP'!s@4!yP+O!yP-Q!yP2Q!yP<S!yPE!t;+R!to,P!tU1R!to,!s@4!to+P!to-R!to2R!to<T!toB!{?>UQ2>fT!{?8T!{?CQ!{?0Q!{?RR!{?<R!{?<R!{?<R!{?<R!{?<R!{?<R!{?BW!{?ZT!y4,R!xr1U!y4,S!s@3!y4+S!y4-U!y42U!y4<W!y4C!t9+V!tS,T!tS1V!tS,T!tS-V!tS2V!tS<X!tS@!z_>YQ2>fX!z_8X!z_CU!z_0U!z_RV!z_<V!z_<V!z_<V!z_<V!z_<V!z_<V!z_B[!z_ZX!xp,V!xp1Y!xp,W!xp-Y!xp2Y!xp<[!xpA!t7+Z!t7,X!t7-Z!t72Z!t7<\!t7>!z#>]Q2>f\!z#8\!z#CY!z#0Y!z#RZ!z#<Z!z#<Z!z#<Z!z#<Z!z#<Z!z#<Z!z#B_!z#Z\!xT,Z!xT-]!xT2]!xT<_!xT?!sc%^!ss2^!ss<`!ss<!yG>aQ2>f`!yG8`!yGC]!yG0]!yGR^!yG<^!yG<^!yG<^!yG<^!yG<^!yG<^!yGBc!yGT24f`!x82a!x8<c!x8=!sa%b!sa<d!sa:!xq>eQ2>fd!xq8d!xqCa!xq0a!xqRb!xq<b!xq<b!xq<b!xq<b!xq<b!xq<b!xqBg!xqWd!w~<g!w~;1U!s%$VQ1WQ1mfdO1O2g00[6S2_!s7&g00[RS2`Q1PQ1RO2S2aO!#:+&!sa+q!sa%Q2_!s2&Q!sL7v!sL-v!sL<y!sL-y!sL<|!sL-|!sL;20!sL,!s2%!sL/!sI%3!sI-3!sI-!s$,!{D>iQ2>fh!{D8h!{DCe!{D0e!{DRf!{D<f!{D<f!{D<f!{D<f!{D<f!{D<f!{DBk!{DRa!xf-!up%!xf%!s2$!y48qfg!zN-g!zN<!sL,v!sL<y!sL-y!sL<|!sL-|!sL;20!sL,!s2%!zN7!sI,3!sI-!s$,!ua3h!ua-h!ua<!sL,v!sL<y!sL-y!sL<|!sL-|!sL;20!sL,!s2%!ua7!sI,3!sI-!u_+!}/=mQ2>fl!}/8l!}/Ci!}/0i!}/Rj!}/<j!}/<j!}/<j!}/<j!}/<j!}/<j!}/Bo!#EaT!y~-j!y~-j!y~<k!y~-k!y~<!sL,y!sL<|!sL-|!sL;20!sL,!s2%!y~7!sI,3!sI-O!|_8vfl!u9-l!u9<!sL,y!sL<|!sL-|!sL;20!sL,!s2%!u97!sI,3!sI-O!|7CqQ2>fp!|78p!|7Cm!|70m!|7Rn!|7<n!|7<n!|7<n!|7<n!|7<n!|7<n!|7Bs!|7^!u<%!yV'n!yV<o!yV-o!yV<!sL,|!sL;20!sL,!s2%!yV7!sI,3!sI-O!{g6yfp!ti-p!ti<!sL,|!sL;20!sL,!s2%!ti7!sI,3!sI-O!{?AuQ2>ft!{?8t!{?Cq!{?0q!{?Rr!{?<r!{?<r!{?<r!{?<r!{?<r!{?<r!{?Bw!{?^!tz%!y-'r!y-<s!y--s!y-<s!y--s!y-9!sI,3!sI-!tA7t!tA-t!tA<t!tA-t!tA9!sI,3!sI-!zG@yQ2>fx!zG8x!zGCu!zG0u!zGRv!zG<v!zG<v!zG<v!zG<v!zG<v!zG<v!zGB{!zG^!t`%!x^'v!x^<w!x^-w!x^9!sI,3!sI-!sq5x!sq-x!sq9!sI,3!sI/!yO=}Q2>f|!yO8|!yOCy!yO0y!yORz!yO<z!yO<z!yO<z!yO<z!yO<z!yO<z!yOAp+01@!yR]!tI&!x9'z!x99{!x9-{!sI+g00[of{!w@/g00\VS2bQ2_!s?1!sr$!s5'f{!xx%!sM$|!sM=|!yE?p+01CQ2>p+01B!yK7!s?,!yN>~!yN0~!yNQ!wB$!yQ;!sC9!yT&!sC9!yW&!sC9!yZ&!sC9!y]&!sC9!y`&!sC2!yc;E!#_QT_f}!xs2]6S2cg00]WS2dg00^eS2eQ1]!wZ$g00`1S2f!x0$g00a;S2g!wV$WQ1B!z1$!s/0f~!s@;!s/d!u''!s6'SQ2YQ1BO!$a6,!s$/S2h!s/%!sV'!xq'!s6'q!s62v!s62y!s62|!s61!x0+!s6'!w{'!te;p,2F1g00aXS2iO4S2jO3S2kg00bbS2lg00d0S2m!$sW0!s%~!s%'lO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{O1S2|O1S2}O1S2~O1S30O1S31O1S32O1S33O1S34O1S35!{A$1S36!s/%!s$1S37O1S38O1S39Q1gQ1lQ!v6%!s:%:O1S3;O4S3<Q2WQ2dQ2lQ39Q1o!sP-!sK$=O1S3>O4S3?!sP1t!sP-!sK$@O1S3AO4S3B!sP1w!sP-!sK$CO1S3DO4S3E!sP1z!sP-!sK$FO1S3GO4S3H!sP1}!sP-!sK$IO1S3JO4S3K!sP021!sP-!sK$LO1S3MO4S3N!sP%g00e>S3Og00fLS3Pg00flS3QQ2mQ36O1S3R!s1$!vq$SO4S3T!s_+g^!t&&!${_%3UO1S3VQ2YQ2dO1O3S3WO3S3XO3S3YO3S3ZO3S3[O3S3\O3S3]O3S3^g00hlS3_!#3:&!$T$'!{w'!s0+flg00j<S3`!}H11BQ1C!s9,AO1f0O3i231zpB0123g00jZS3aQ1P!$ox&!s%%f!u/%bO1S3cO1S3dO2S3eQ2_Q1WQ1PO2S3f!#;c%3d!#BV%WQ!#m%$!sS%gO2!#6?'000S3h!#C2&!sd$ig00kBS3jg00k^S3k!s`%f1O3pB0000i242Ha!tv$4S3lQ3iQ3j!tA'!t'/!sF$mQ!u<+!u+%nO2S3oQ!tt,n!tt3!sH$p!tt3q!t7&!t_&n!t_,!tY'r!tY1p!tY3sQ1Ji256__sat2pB2125i26!s6%3!s6$6i27!s6%4!s6$7i28!s6%5!s6$8S3t!t1$BQ2Yg00lBS3uO1g00lnS3vQ!s3&mNS3wQ1Bf1O2S3xg00mlS3yQ1B!sE$nJS3zg00nnS3{!s;'oYS3|g0108S3}Q3}g010XS3~g0118S40Q1Bg011cS4!yV%3O2S42g012FS43Q42O4g012mS44O7g013MQ!t'&Q3~O2S45g013of0f2g014aS46Q2BQ3PO2S47Q!$u4%15;f0f2O2Q3PO3dg015g!#:5$f1O3O4S48i294__ff!v/$9i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!wl$<S49!{d+f0f0O3!wd$<S4:f0!{u&BO1O1i2=7__arith!sn$=i2>;liafast_de!t:%>g016FS4;!#;4-`Q1Pg016fQ21g017CQ1lO1O2O2S4<O2g017cS4=!sY-4<Q!xE-!x3$Q!x;&Q3xQ!x#+18FS4>!vu,|Q!wp$Q!wk$8jS4?!sB7Q3z!s=8!xA'9NS4@!w&%O2S4Ag01:1S4B!xA$Q44O7S4C!sk@Q!xv$:XS4Dg01;?S4E!s<$!s|%!xO$FQ1<O3S4G!sy&O7S4HQ27Q3}O1Q4HO8Q45Q48!xC%!x7%!x-%!w~'I!ss$!#HG%f0O2S4JQ2_f0!#Hc2!{[$4KQ2_f!#H\&!}>-<S4L!xX/fJO!}A%=!x@%O3O6O8Q2:Q3v!%,u$4MQ4M!#Da&?Q4MO1S4Ng01;bS4O!#7'%CQ1LQ1^g01<hS4PQ!#CH$DQ!#CC?!xn$Q!#An7A!#An1A!#An1A!#An1A!#An1A!#An1A!#An1A!#AnAQ2iO4S4QQ39O2S4RQ1gO2O1Q1l!~E$>2Q4M!wK%SO!%:9$Bg01>TS4Tf0O1Q4PQ4QQ3;O2O3O2i2?2bs!x8$?O2eQ!#Fn+Q2jQ3<O4eS4UQ2cQ2dQ2kQ3?Q3]Q!#;$-!$]q%!|@'!s0+fhQ!#:{%!sB,!#:{'!vX'!~E%0123!|v&49Q!~N%!sH$!~N$!xr/Q4;!sv-4<O2Q4=!s80!sn'IQ!yd%!sn'fF!yd;!y\/4NQ!yO3Q4RQ1o!w%+Q!vu,Q!vp1>!vp%!vj<?!vj$V!vj-BQ3\!vj0!$X+%!vN+!s0'fd!vj'v!vj5v!vjDv!vj=v!vj4v!vj=!sn'fB!vj_t!vjFA!vjBB!vj$W!vj-EQ3[!vj0!$Rw%!vN+!s0'f`!vj'y!vj5y!vjDy!vj=y!vj4y!vj=!sn'f>!vj_w!vjFD!vjBE!vj$X!vj-HQ3Z!vj0!$NJ%!vN+!s0'f\!vj'|!vj5|!vjD|!vj=|!vj4|!vj=!sn'f:!vj_z!vjFG!vjBH!vj$Y!vj-KQ3Y!vj0!$JU%!uD'!s0+fX!vj&!sB,!vj+!#8x'!vj<!sH%!vj8!sv,!vj'!s8/!vj2!sn+f6!vj_}!vjFJ!vjBK!vj$Z!vj-NQ3X!vj/!$G@&!vj+!s0'fT!vj'3!vj53!vjD3!vj=3!vj43!vj=!sn'f5!vj^21!vjFM!vjBN!vj$[!vj-TQ3Wf0Q2_Q4P!sI$RO2S4\!s4'SO2S4]!sp6TO4e!sm-!#S%'!w7$=p,2raQ1=!ts$=Q1Lg01?QS4^g01?oS4_Q1<!#@'$`g01@YQ1!%T0'4a!u^%LQ4`O1O3i2@1b!uG$@g01A7!#dL$,4HretO2!#a,%C!%Sw3O3S4bO2fxO6!tS+Q4^!uN'UO2S4cQ!t;-cO1O3!u]4VO4eg01BG!u_%O2O6S4dO6!s$1g01BhS4!sa0!#W\$3<Q3^!#M,$feQ4fg01D5S4g!su$!sV'CQ4QO3S4h!s['V!s/'!#W@%Q!#X&&Q!#X]'!#Y8'!#Yk'!#ZF'!#Zy'3<!#W_+!s$/S4i!s,%jf0O4Q4!tV/Q4jO4S4keQ4kg01EIS4l!v_'!#e8$Q2XO2S4mQ1L!|P&!#f--!sK'!wV&M!wQ$O2S4nQ1OO3S4o!sR52!y|$pQ1TO3S4qQ3jO2S4rO2f}Q4lQ4oQ4rf|!s1$qQ3jf{Q1JO4O4O4!sr,!t^$Q!#IN'E!#INDA!#IN8B!#IN1B!#IN1B!#IN1B!#IN1B!#IN1B!#IN1B!#INHs!}@$!vz14n!uZ&4s!}P$!sD2p!sD-9!sD&3j!#ig$S4teQ4teg01EdQ4s!vB&Wg01G2S4u!#J<$GRS4vO2S4wg01H`S4xQ1BQ4vQ1IQ3RO4Q2WQ4wQ!s=,MQ3S!s=6PQ39O4Q2YQ4w!u]'S4yO3S4zeS4{Q4zQ4l!#Ov'!v5%2S4|Q2_!s3$!#]i&!%^$$4}O2S4~!#~g2!#kz+S50Q2_!#j/,3pO2S5!s@$!s[2SO2S53!sT$SQ3gO2S54O2S55!z4%56O2!z#$|Q4~Q3eQ3hQ3lQ!#];+RO2S57!#]3+1R!#]3+a!#]$158!#]$/1R!#]$359!#]$/!sh0!sF$:Q3oQ3qQ3rQ3sp-0!y^$!#W#;Q!#Vz8Q!#Vu94Cg01I@!sB7f3O6S5;O7!#UX+C!#UXBi2A4__p!#Zf$AS5<!t~&1UQ4Jf1O2Q4K!#U>-!s+$AS5=f0Q1Vp+01IQ1YO2!s0$!y&%!#_Z$=i2B7!#_z$!s7%Bi2C!s7&!#_l$Ci2D!s7&!#_m$Di2E!s7&6!s7$Ei2F!s7&7!s7$Fi2G!s7&!uH%G!x]057Q58Q59Q!wI~3~Q5;!#ZVBQ4!#ZF'YO!#[6&!w^-!seDD!se&4}!se,!x8B!x0%!x,+f1Q1Vf0!tO%2!#ZU$4}!#ZS0!x;%!x8$!~0&I!x87!x,%!wz%!wo%!wd%!wY%!wN%O4Q4lQ52Q56!s/$0Q51!wbGQ5<Q!yc$51!~i,p,5Hlook!tOO!~V1!t//!tG,!xw~!xw<DQ!#`E%FQ10Q3bO1O3!#a7&5>!y&-5>!xPU2_f0Q3p!xP,!#j=1!xP,50!v}a!xN&5Q3j!s/$3Q54!}2~!}2<!w6A!}%%RO2S5?Q!#eB-Q5;O7S5@!}8JAQ4Bg01Id!x4&5?O3S5A!}@Y!|l$Rf0O!%_U$5B!#9|&Qf1!t{&C!}N<!%tj$3gO2!s0$p,3HspO3S5D!x&M!#5z~!#5za!|%/cO1O3S5E!#iB+5F!wvI5AQ4DQ!s`,!#6$X3gO2O2S5GQ2_Q5C!#uL2!#6+0R!%g6$!w\3H!w\MO4!#G80!#@|%g01JGS5I!#G:%F!#G:DB!#G:8C!#G:1C!#G:1C!#G:1C!#G:1C!#G:1C!#G:1C!#G:G5JQ36O2S5K!#BQ$5K!#:r$!#Ch05IQ5JQ37O2S5L!sO&L!#5/&!sO68O2S5M!sO&M!x$&!#G^+5NeQ5Neg01KQQ5JQ2WQ4ug01L`S5OQ1BO2S5PQ4xQ!s4$Q36Q4}O4S5QQ2WQ!s@07Q3p!#GR$!s=08Q3g!#GR$5PO1S5R!#GU%5SO2S5TeS5UQ5TQ4lQ!~`,W!v4%1bf0O2S5V!u4&V!%uI,;O1O1S5WO1S5X!u@%Y!z4$!$;E$!sq4!$%%$!sv%Z!sv&Z!%vA<2Q5WO!$,|25[O1S5\!t<%]!t<%S5^!vk$Q1Bp,3HF0f0O1Q5YeQ5Ye!|L$0Q4lQ!sL$!sJ'1!sJ%]eQ5]!sJ'!{F%!u22g01M?S5_!{G&H!{GED!{G9E!{G2E!{G2E!{G2E!{G2E!{G2E!{G2E!{GI`!xA%3S5a!wI&aQ!x+%!x%8Q5_Q5`!x&-3S5b!s_&bQ!wO%!s_&!{6%S5ceQ5ceg01NJ!vS&G!vSEC!vS9D!vS2D!vS2D!vS2D!vS2D!vS2D!vS2D!vSGQ!|^21bQ5X!s=6!vB%Q5\O4Q!|r&2S5deS5eQ5dQ4lg01OY!#XW%GQ5`Q4xg01PgS5f!$%-$R3!$3G&RO3S5gQ2\O4S5hO4S5i!#@Z%!#O,%2!$CR%!%&/&2S5jQ2aO2!#E0~Q!#?yRS?S5kQ!#;:%@!tB$1O2!#E%'!#;AO!#?p+^Q5C!so%!#;85Q!#?R~!#?RO!#>NK!v@'!#C>$lQ4BQ!$%Z+!vAPG!y&&5C!#V4%a!vA9!#>7Q!#X%'^Q4PQ5`!#~O$5m!wK&!tC'm!tC,O2eg01SbS5nQ5`Q5gO2eQ2Bp-0g01TmQ!{X$Q5hO3g01UJ!{{-g01VT!sF-S5oO4Q!sm&oO2!$JV,101eQ5ieQ1JO4g01W1!|k/2WQ4u!so%O2S5pQ5hQ2YQ5!&%M$5qO4S5reS5sQ5rg01X@S5tp,2fxQ1]g01YRS5uQ2yQ2W!$3i$Q2YQ2B!sc%vQ2WQ1?Q4vO1g01ZnS5w!s9-Q!s4mY!s4'!#e835xQ4yQ5SQ5qp+01IQ2!#6]<E!#6]'S5y!sF'mp+01F!#6`1F!#6`1F!#6`1F!#6`1F!#6`1F!#6`1F!#6`:S5z!#6a&Q2!&5f&2=!&?o&<Q2=O2dO3S5{p!#<g$?g01\;S5|Q3UQ2WQ4vQ2m!#6r$!s4%!s='g01]JQ39g01^XQ1R!#`N$}!sZ-dO1S5~!s7-eO1S60!s7-iO1S61!s7-jO1S62!s7-kO1S63!tI';!s/'>!s/'R!sR,2pO1S64!s@33S!sI-sO!t<-2t!s40u!s40v!ug,A!s/'D!s/'G!s/'J!s/'M!sa-|!so0}!s40~!s4/30!s401!s402!s403!s404!s405!xl%!z~$3!s$GS65!sC?6Q2Yg01_fS67O1Q1aQ3LO1S68Q!#Fr2L!#E/>!s%~!s%@5[O1!s$?S6!&=|?!s$GS6:!s,%;!#J#5IQ!s=8F!s=9C!s=9@!s=9=!s=9:!s=/!#Ky71FQ!um$!#K~61FQ!uF$!#Bb6!t=7!#Bb&!sB8c!s=9d!s=9e!s=9i!s=9j!s=9k!s=9l!s=82n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=830!s=9!yl932!s=93!s=94!s=95!s=%!#TH&!s$qS6<!t?$fQ5gQ2YQ5fO1O3S6=Q2Y!#AY%5fO2O1S6>!sF'Q2WQ4u!s%'v!#W+$6?Q5OO2S6@Q4vO2S6AQ4xQ!s4$!s/$?Q5OQ4x!sV%!#L8$O4!$+}$3M!ul%!sYD1}!sY+J!sYKz!sY+G!sYKw!sY+D!sYKt!sY+A!sYKo!sY+>!sYKg!sY+!y>$YQ6A!#Ap36BO9S6CQ4jQ46!#[r$a2S6DQ3v!$&i$2S6E!t-$!s9+Q!sU$O4S6FO2Q1CQ6Eg01bAS6GQ1]Q!#Fh$3PQ5vQ5xg01cHQ2=!#E6$g01dZQ1BQ5yO2Q5qO5S6HQ!$'|&8Q6FO3dQ47g01e:S6IQ16f0O1Q16f1O1Q1!#~{$6f2O1f1f0!$2u+_f3f2O2!s/%1O2O3S6J!#Kt$!sI,2!#w|$_f2f0O2!sc&6f3O1!&a%$!#{N%6KQ6J!sB&4O1!t$$!sB&g01eXf2!tJ%f0n20!#J`&12!s-%0i2H2b!$4A$Hi2I2b!#yW$Ii2J1n!s1$JQ!uO46KpB112H!s+$I!s+$Jf0Q1<Q2>Q1LQ2=O1S6LQ46Q1BQ2=!w>%!uL$!sK%!uN$Q1<Q6LO2O3dO4i2K1!#NY$KS6Mf4!&c^$f0OL!$q]-g01f<S6N!#YT%J!#YTDF!#YT8GO!#Hz&!#Ir$!s6-v!s62y!s62|!s61!#Ir$!s6-3!s6+!#]%C6Og01gGS6PQ6CO1S6Q!y;%UQ!&P~&Q!&Py$1hQS6Rg01i_Q4yg01jmO2S6SQ6Q!#sY$\O3S6T!$-&%!$p~'L!yr'U!#Rh,1!vf%l6S6V!#PC%IQ6OQ6CO4!$u]4JQ!#KK$IQ2?O5S6W!$u`+!$/7%!u;$m@S6X!u;&YO2O1g01nHS6ZQ6O!se$g01oUS6[!sJ&\O3!$v=%O!$rQ/!$w:/!xV+K!xVEG!xV9H!xV2H!xV2H!xV2H!xV2H!xV2H!xV2H!xVI]Q!xI0!wp5M!wp'^!wp2Q!wk+JQ6]!wk:K!$zJ%J!wk&_!wk5]Q!w^%Q6ZQ6!sv'!wL9!${^@L!t:&K!${^:K!${^A!vU$!$2~-!s72!${dJIO1O!${d;!sC5!${d,!sC5!${d,!sC5!${d,!sC5!${d,!sC5!${d,!sC-!${d:N!${dPS6`f0!|83M!|8EI!|89J!|82J!|82J!|82J!|82J!|82J!|82J!|8Ia!|8C!&3]%S6b!|8<LQ6a!|8:M!z|&!&7^$S6c!|85a!|8/a!sv&!|83!w;0N!w;EJ!w;9K!w;2K!w;2K!w;2K!w;2K!w;2K!w;2K!w;IdQ6Qf1!w;51D!#@,$!wA&P!wA'e!wA<MQ6d!wA:N!wA&M!wA&f!wA+1!wA'd!wA/d!sv&!wA1!#4K@P!t2&O!#4K:O!#4KEL!#4K2L!#4KTM!#4K>M!#4K>M!#4K>M!#4K>M!#4K>M!#4K>M!#4KDR!#4KRgf0!|0,P!|0EL!|09M!|02M!|02M!|02M!|02M!|02M!|02M!|0IhQ6Qf3!|086!|0-!&81%S6i!|0<!$Lr&Q!v1EM!v19N!v12N!v12N!v12N!v12N!v12N!v12N!v1Ij!~F:Q!}:&!&>H$S6k!}=+4!~F'j!~F/j!sS%!~F3!w/57!w/-T!w/'l!w/<Q!w/&R!w/EN!w/9O!w/2O!w/2O!w/2O!w/2O!w/2O!w/2O!w/Im!w/:R!w/&Q!w/&n!w/+5!w/'m!w//!uJ$Q!w/1!#6M@T!t0&S!#6M:S!#6MEP!#6M2P!#6MTQ!#6M>Q!#6M>Q!#6M>Q!#6M>Q!#6M>Q!#6M>Q!#6MDVf1O2S6o!#6PNpf0!{y39!{y$6oO3S6q!{p<T!{p&U!{pEQ!{p9R!{p2R!{p2R!{p2R!{p2R!{p2R!{p2R!{pIr!{p:U!zf&!&C&$S6s!zi+8!{p'r!{p/r!sS%!{p1!vP/U!vP&V!vPER!vP9S!vP2S!vP2S!vP2S!vP2S!vP2S!vP2S!vPIt!vP:V!vP&U!vP&u!vP+9!vP't!vP/t!sS%!vP-!#3@@X!t-&W!#3@:W!#3@ET!#3@2T!#3@TU!#3@>U!#3@>U!#3@>U!#3@>U!#3@>U!#3@>U!#3@DZ!#BgRvf0!{?,W!{?&X!{?ET!{?9U!{?2U!{?2U!{?2U!{?2U!{?2U!{?2U!{?Iw!{?:Y!z7&!&G4$S6x!z:+<Q!$hQ-Y!uwEU!uw9V!uw2V!uw2V!uw2V!uw2V!uw2V!uw2V!uwIy!}U/!t7$X!}U1!v83Z!v8&Y!v8&z!v8+!$q4$_Q1<!yz'Q4b!y]$1!sW,O3S6{f!$dI$0!t+&!sj4!v|'Z!v|EV!v|9W!v|2W!v|2W!v|2W!v|2W!v|2W!v|2W!v|I|Q3U!v|+|!u|&YQ67!}U$!w%;[!w%&Z!w%&}!v=+>!w%3[!w%$S6~O2O1S70!s],!~:'ef0O1S71Q6{g020^S72Q1=Q70!~m$!tI3\!tI&[!tI%73!tI+?f0!s?,!$|;%@f0Q6~g021:Q6~O1O6S7!|['!u+06~!tg/S75g022FS76!#8J=]!tY&!&JF$S77!#8M5\!#8MEY!#8M2!&Jh=S78!#8P:ZO1O1S79!#8S:!sF&:!#8V:!sF&;!#8Y:!sF&<!#8\:!sF&=!#8_:!sF&>!#8b:!sF&?!#8e@_f1O2S7@!#8hJS7Af?Q!yi%!sh%\!zP$!ys,!w~-@!yY%\!yY2!x<+RO6S7B!s^'!z9-!sH+!z<'S7CQ4l!t06!y04S7D!v-,1Df@Q2@O2S7EQ78O3S7F!sD3DO2S7GQ79O3S7H!sD3GO2S7IQ7:O3S7J!sD3IO2S7KQ7;O3S7L!sD3KO2S7MQ7<O3S7N!sD3MO2S7OQ7=O3S7P!sD3OO2S7QQ7>O3S7R!sD3QO2S7SQ7?O3S7T!sD3SO2S7U!'E%/7V!xm01DfBf1O2Q!xg3S7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`f0Q4lQ7FQ7_g022`S7aQ1=Q7E!#7}/]!#7}DY!#7}8Z!#7}1Z!#7}1Z!#7}1Z!#7}1Z!#7}1Z!#7}1Z!#7}G7bg023>S7cQ66!yf$O!%,7$!u0$O1f<Q2@O1S7dQ46!v~$!s@'O2!%-$'!v2$!s='3!%/x$!s8&ZO1!s3$CQ1=!#gw$!#4~-[!${[/7e!s:2!#FP4!|v%S7fg024HS7!wB$!t;$!t>'!t-0Z!t-1h!s:2!t-1S7i!#}5%1=!yO%Q1LO2S7jg024e!sv6kg025GS7l!$x]%!sE0!$}w/!v%%2Q7hO3S7mQ7eQ2BQ!s_+\!s~1n!sb4!z`$o!ve$!yj$^!u]%f!sC$^!uH=pO3f1!t3&!&VQ/S7q!%8L0p+01`!%8G0!w3$Kf0O1!t^4!|;$r!%Uz+1!$R13g02!$QA$!%[=$2O2f1g026I!zP%4S7s!$RQB!$Uk@!%:y$!%6E%2S7tQ4D!$o[,!$~E'!t&W2Q4DQ7t!sr3!s[D3!s[,S7uO8!%#hDL4__x!#9w$L!vg'_f1f0!$u+%f2!$+X&f2f3O3S7v!#5''!$T70Lf0!wj1`f2fQO4!x@9n200212@!yD&11000!s'$i2M2b0!sU$M!s+$@O8Q1DfA!#9c%wf0O6i2N1A!sD$NQ4lQ7HQ7^Q!#5v%G!#5v%7bQ!#3[%D!#3[%79f<Q2DO1S7x!#3T%79O2S7yO6Q7H!#3>'!#5w%[!#=|$z!#3F1!sC%\!#O}$!~n%!ss'zO2!ty&DO2f0O6S7{!tt-JQ7]!tt'I!tt4G!tt':f<Q2GO1S7|!t#':O2S7}O6Q7J!tt-q!tt-~!tt3q!tt<~!tt+G!tt&80!tt-LQ7\!tt'K!tt4I!tt';f<Q2IO1S81!t#';O2S82O6Q7L!tt-v!tt,83!tt3v!tt;83!tt+I!tt'4!tt-NQ7[!tt'M!tt4K!tt'<f<Q2KO1S85!tt'<O2S86O6Q7N!tt-y!tt-7!tt3y!tt<7!tt+K!tt'8!tt-PQ7Z!tt'O!tt4M!tt'=f<Q2MO1S89!tt'=O2S8:O6Q7P!tt-|!tt-;!tt3|!tt<;!tt+M!tt'<!tt-RQ7Y!tt'Q!tt4O!tt'>f<Q2OO1S8=!tt'>O2S8>O6Q7R!tt,!#>M$!tt&?!tt2!sC%!tt8?!tt+O!tt'@!tt-TQ7X!tt'S!tt4Q!tt'?f<Q2QO1S8A!tt'?O2S8BO6Q7T!tt-3!tt-C!tt33!tt<C!tt+Q!tt'D!tt-VQ7W!tt'U!tt4S!#@m'Q5jO1S8Ef<Q2SO1S8F!t/'EO2S8G!#@j+UQ8EO3S8!#4N&8E!t{1!#E`'!tv&!#?z0Q5j!%$U$7j!%jpF!$fZAlQ!%o>%!#:6$!#9R?!tT$!%W8$^Q1Qf0!$d~$1R!vU$!%m{%f0!u5&!#8t-!#8?'S!w$'I!w$&2UQ2]f:!#=`$gS8Jf1Q2!'f-F!'e''Q2[Q47f0O5O2i2O2Hr!t|$O!s+$1!$~Q$!s$1i2P3Hms!tP$P!#:m%Pi2Q4__rc!s4$Q!sc$Pi2R4Hinv!s4$R!#<2$n211100001012!#AQ%!#;K$i2S3Hf!tL%S!sSET2H!'f4$T!sRC!s+$2!sL'0!sL-!$DP$i2U1e!u-$Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!u{%Yi2Z4Hsc!#9'$Zi2[3Hs!v$%[i2\2C!$EF$\!$E5$!&6`-}O2!%Qy,!&%q&!%MU+BQ!%My2!%N3'!%NE'!%NW'OQ2\Q3QQ3RQ3SO4S8KQ3WO3S8LO3S8MO3S8NO3S8OO3S8PO3S8QO3S8RQ!%ju18QQ!%gC18PQ!%ci18OQ!%`718NQ!%\]18MQ!%Y'18LQ!%UQ-!to$f0Q1VQ4]Q4\!%U;48KO4eQ!%RM4Q!%RH98RO3O4S8SeQ8SQ!%RC$!%R348KQ!%Q6%8T!%Q658TO4S8UeQ8UQ!%JH$!%%w$!$x6$5sQ5rQ!$mb+Q!$m]-2\Q!$m]+8VQ!$l335yQ!$j70!$iu+Q!$ipDQ!$i\'!$iT'!$iL'!$iD'!$i<'!$i4>!$hi&!$i++SQ!$er?8W!#b:&Q68Q6<Q6=Q!$VN,6BO9S8XQ8TQ46Q!$QU3!s@$O4S8Y!#Gc$6EQ!$QP1!vK%!$Q0/8Y!$Q0$Q!$MB<Q6NQ6OQ6PQ8XO1S8Z!$Jz7Q6RQ6SQ8ZO!$Jf'8[Q!$JO3Q!$JJ08X!#l&'!$J07Q6X!tD&\!#e\'!$I~$Q6[!s@&]O!$IyH6]Q!u208[Q!$GLB!tm/!$G27!te-!s\&!t]:Q!$BC06a!tZ5!$?nA!tZ/!$?T7!tZ-!$?T%!tZ4!tL'dQ8Z!$=>,8[Q!$<yB!tL/!$<_7!tL-!$<_%!tL2Q!$7p&6hQ8Z!$5Z,8[Q!$5=?6j!tL0!$2e7!tL-!$2e%!tL3!t:,!$2H>6m!t:0!$/p7!t:-!$/p%!t:0Q!$&~&8[Q!$&j?6r!t:0!$$:7!t:-!$$:%!t:1!$$:06t!sx0!#}b7!sx-!#}b%!sx-Q!#xs26w!sx0!#vC46y!sx/!#t,%!sx/71Q6{Q74Q75Q!#mD$!#h?$BQ!#g$$7DQ!#bT/Q!#bO1!#FE$8W!#`4,OQ!#_~+O!#_w1O!#_p+OQ7f!#En2!#>T'Q7iQ7jQ7kQ!#]--7nQ!#\^&!sQ/!#\>$!#\&'!#[@7Q!#Zxa7t!%KE0!#ZhbB!#Zh5!#Z;F!s+$!#Z3&1V!#Z3%!s/$2O2Q!#Z#>p+01`!#BW,!#Z#=Q!#_,'!%xm'!#`4'!#_t9!#ZZ;!sO$!#ZT+!#ZJ$!s5$!#ZEB8W!#ZE-Q7xQ!#Z3&!#Y8I8W!#Y8-Q7|Q!#X~&!#X'I8W!#X'-Q81Q!#Wq&!#VvI8W!#Vv-Q85Q!#Vd&!#UiI8W!#Ui-Q89Q!#UW&!#T\I8W!#T\-Q8=Q!#TJ&!#SOI8W!#SO-Q8AQ!#S=&!#RBI8W!#RB+8EQ8FQ8GO6Q8HQ!#O%4Q!#N|$[!#NP-!yz$!#NJ=!sj$!#NC'!s+$!#N;%!s+$R!#M2GS!sLH!#M~c!tl$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!sp$\f0O1i2]1si2^1ln200112]01021112^!s'$!sV$]i2_3R2!vK%_i2`3R2!#N1$`!t\+0!u&9i2a3R2!s3%a!u17!sS1b3R19!s3$b!sSEc3R18!s3$c!sSEd2R!t#%d!sREe2R!s~%e!sR=i2f3Hg!#ST$fi2g3Hm!v>%g!t-Eh3Hm!v^%h!sSEi3C!w@&i!sSEj3C!w`&j!sSEk3C!w`&k!sSEl3C!w`&l!sSEm3C!w`&m!sSEn2C!t#%n!sREo2C!s~%o!sREp4Hms!s4%p!sTEq3Hag!s3$q!xc?r5Hbest!sO$ri2s2H!w5%si2t2H!wn%ti2u3H1!#^]$ui2v3H1!s@%vi2w3Hs!#ZO$wi2x2HI!s2$xi2y4!t#+yi2z2!sL&zi2{2m!&BV${i2|1m!s1$|i2}4reg!s?%}o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition trip_clob : list reg := [8; 9; 11; 12; 18; 19; 20; 21; 22; 28; 31]%bv.

Lemma trip : forall regs m ms sv cur best chain se se1 nice limit,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 28 = zw (szwrap 32 chain) ->
  getr regs 14 = zw W -> getr regs 15 = zw (W + strstart) -> getr regs 7 = zw (W + strstart + 258) ->
  getr regs 8 = zw se -> getr regs 31 = zw se1 -> getr regs 6 = zw PV -> getr regs 5 = zw (ds_w_mask ds) ->
  getr regs 17 = zw limit -> getr regs 16 = zw nice -> getr regs 29 = zw (W + 5) -> getr regs 30 = zw 250 ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= nice <= 258 -> 0 <= limit < 2 ^ 31 ->
  let '(s', best', se1', se', cur', chain', cont) :=
    longest_match_body (set_match_start ds ms) cur chain best nice limit se1 se in
  exists R m' ms',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0x94)) : word) m s6p_rom)
          (mkst R (if cont then ((waddr! (AddrP.f_longest_match + 0x94)) : word) else ((waddr! (AddrP.f_longest_match + 0x220)) : word)) m' s6p_rom)
    /\ LINV m' ms' sv /\ s' = set_match_start ds ms'
    /\ getr R 11 = zw cur' /\ getr R 12 = zw best' /\ getr R 28 = zw (szwrap 32 chain')
    /\ getr R 8 = zw se' /\ getr R 31 = zw se1'
    /\ 0 <= best' <= 258 /\ 0 <= se' < 256 /\ 0 <= se1' < 256 /\ 0 <= cur' < 2 ^ 31
    /\ (cont = true -> 1 <= chain' < 2 ^ 32 /\ chain' = wrap32 (chain - 1) /\ 1 <= cur')
    /\ (forall r : reg, reg_in r trip_clob = false -> getr R r = getr regs r).
Proof using HPV HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hprev Hsp Hstr Hwin Hwm pb_get wb_get wb_neI.
  intros regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H14 H15 H7 H8 H31 H6 H5 H17 H16 H29 H30
         Hcur Hbest Hch Hse Hse1 Hnice0 Hlim.
  pose proof (body_step regs m ms sv cur best se se1 HI H11 H12 H14 H15 H8 H31 H29 Hcur Hbest Hse Hse1) as HB.
  cbn zeta in HB. destruct HB as (R1 & Hms1 & HC & Hfr1).
  unfold longest_match_body, MAX_MATCH. cbv zeta. rewrite ?sms_window, ?sms_strstart.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hwm' : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (Hpb _ Hwm') as Hcur'.
  destruct (negb (arr_get w (cur + best) =? se) || negb (arr_get w (cur + best - 1) =? se1)
            || negb (arr_get w cur =? arr_get w strstart)
            || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1))) eqn:Hrej.
  - (* [comment removed for export] *)
    cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
    destruct (next_step R1 m ms sv cur chain limit HI
                ltac:(via1 Hfr1 H11) ltac:(via1 Hfr1 H5) ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H17)
                ltac:(via1 Hfr1 H28) ltac:(lia) Hch Hlim) as (R2 & Hms2 & A11 & A28 & Hfr2).
        destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
      [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms2 |- *; cbv beta iota zeta.
    all: exists R2, m, ms.
    all: split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
    all: split; [exact HI|]. all: split; [reflexivity|].
    all: split; [exact A11|]. all: split; [via2 Hfr2 Hfr1 H12|]. all: split; [exact A28|].
    all: split; [via2 Hfr2 Hfr1 H8|]. all: split; [via2 Hfr2 Hfr1 H31|].
    all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
    all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
    all: intros r Hr; rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
         rewrite (Hfr1 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity); reflexivity.
  - (* [comment removed for export] *)
    destruct (HC eq_refl) as [A18 A9].
    destruct (cmp_loop 33 R1 m ms sv 0 cur best HI
                ltac:(via1 Hfr1 H15) ltac:(rewrite A9; f_equal; lia) A18 ltac:(via1 Hfr1 H7)
                ltac:(via1 Hfr1 H12) ltac:(via1 Hfr1 H30)
                ltac:(lia) ltac:(reflexivity) ltac:(change (Z.of_nat 33) with 33; lia) ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & B9 & B18 & Hfr2).
    pose proof (lm_cmp_loop_bound 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258) ltac:(lia)
                  ltac:(replace (strstart + 258 - (strstart + 0 + 2)) with 256 by lia; reflexivity)) as Hsc'.
    replace (strstart + 2) with (strstart + 0 + 2) by lia. replace (cur + 2) with (cur + 0 + 2) by lia.
    set (scan' := lm_cmp_loop 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258)) in *.
    replace (258 - (strstart + 258 - scan')) with (scan' - strstart) by lia.
    cbn zeta in Hms2, B9, B18.
    assert (Hfr21 : forall r : reg, reg_in r [9; 18; 19; 20; 21; 22]%bv = false -> getr R2 r = getr regs r).
    { intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
    destruct (Z.ltb_spec best (scan' - strstart)) as [Cb|Cb]; cbn [andb negb] in Hms2 |- *.
    + (* [comment removed for export] *)
      rewrite ?set_ms_twice.
      destruct (nb_step R2 m ms sv cur (scan' - strstart) nice HI
                  ltac:(via1 Hfr21 H10) ltac:(via1 Hfr21 H11) B9 ltac:(via1 Hfr21 H16)
                  ltac:(rewrite B18; f_equal; lia) ltac:(via1 Hfr21 H15) ltac:(lia) ltac:(lia) Hnice0)
        as (R3 & Hms3 & C12 & CE & CK & Hfr3).
      set (m2 := wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) in *.
      pose proof (LINV_write_ms m ms sv cur HI) as HI2. fold m2 in HI2.
      assert (Hfr31 : forall r : reg, reg_in r [8; 9; 12; 18; 19; 20; 21; 22; 31]%bv = false -> getr R3 r = getr regs r).
      { intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
        apply Hfr21. eapply reg_in_sub; [| exact Hr]; reflexivity. }
      pose proof (Hwb (strstart + (scan' - strstart)) ltac:(lia)) as Hr1.
      pose proof (Hwb (strstart + (scan' - strstart) - 1) ltac:(lia)) as Hr2.
      destruct (Z.leb_spec nice (scan' - strstart)) as [Cn|Cn]; cbn [andb negb] in Hms3, CE |- *.
      * (* [comment removed for export] *)
        cbv beta iota zeta.
        exists R3, m2, cur.
        split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]] |].
        split; [exact HI2|]. split; [reflexivity|].
        destruct (CK eq_refl) as [K31 K8].
        split; [via1 Hfr31 H11|]. split; [exact C12|]. split; [via1 Hfr31 H28|].
        split; [rewrite K8; via1 Hfr21 H8|]. split; [rewrite K31; via1 Hfr21 H31|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [discriminate|].
        intros r Hr; apply Hfr31; eapply reg_in_sub; [| exact Hr]; reflexivity.
      * (* [comment removed for export] *)
        destruct (CE eq_refl) as [C31 C8].
        cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
        destruct (next_step R3 m2 cur sv cur chain limit HI2
                    ltac:(via1 Hfr31 H11) ltac:(via1 Hfr31 H5) ltac:(via1 Hfr31 H6) ltac:(via1 Hfr31 H17)
                    ltac:(via1 Hfr31 H28) ltac:(lia) Hch Hlim) as (R4 & Hms4 & D11 & D28 & Hfr4).
                destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
          [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms4 |- *; cbv beta iota zeta.
        all: exists R4, m2, cur.
        all: split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]] |].
        all: split; [exact HI2|]. all: split; [reflexivity|].
        all: split; [exact D11|]. all: split; [via1 Hfr4 C12|]. all: split; [exact D28|].
        all: split; [via1 Hfr4 C8|]. all: split; [via1 Hfr4 C31|].
        all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
        all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
        all: intros r Hr; rewrite (Hfr4 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
             apply Hfr31; eapply reg_in_sub; [| exact Hr]; reflexivity.
    + (* [comment removed for export] *)
      cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
      destruct (next_step R2 m ms sv cur chain limit HI
                  ltac:(via1 Hfr21 H11) ltac:(via1 Hfr21 H5) ltac:(via1 Hfr21 H6) ltac:(via1 Hfr21 H17)
                  ltac:(via1 Hfr21 H28) ltac:(lia) Hch Hlim) as (R4 & Hms4 & D11 & D28 & Hfr4).
            destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
        [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms4 |- *; cbv beta iota zeta.
      all: exists R4, m, ms.
      all: split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms4]] |].
      all: split; [exact HI|]. all: split; [reflexivity|].
      all: split; [exact D11|]. all: split; [via2 Hfr4 Hfr21 H12|]. all: split; [exact D28|].
      all: split; [via2 Hfr4 Hfr21 H8|]. all: split; [via2 Hfr4 Hfr21 H31|].
      all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
      all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
      all: intros r Hr; rewrite (Hfr4 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
           apply Hfr21; eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma chain_loop : forall n regs m ms sv cur best chain se se1 nice limit,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 28 = zw (szwrap 32 chain) ->
  getr regs 14 = zw W -> getr regs 15 = zw (W + strstart) -> getr regs 7 = zw (W + strstart + 258) ->
  getr regs 8 = zw se -> getr regs 31 = zw se1 -> getr regs 6 = zw PV -> getr regs 5 = zw (ds_w_mask ds) ->
  getr regs 17 = zw limit -> getr regs 16 = zw nice -> getr regs 29 = zw (W + 5) -> getr regs 30 = zw 250 ->
  1 <= cur -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= nice <= 258 -> 0 <= limit < 2 ^ 31 -> (if chain =? 0 then 4294967296 else chain) <= Z.of_nat n ->
  Forall (fun c => 0 <= c < strstart) (lm_curs n (set_match_start ds ms) cur chain best nice limit se1 se) ->
  let '(s', best') := longest_match_loop n (set_match_start ds ms) cur chain best nice limit se1 se in
  exists R m' ms',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_longest_match + 0x94)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_longest_match + 0x220)) : word) m' s6p_rom)
    /\ LINV m' ms' sv /\ s' = set_match_start ds ms'
    /\ getr R 12 = zw best' /\ 0 <= best' <= 258
    /\ (forall r : reg, reg_in r trip_clob = false -> getr R r = getr regs r).
Proof using HPV HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hprev Hsp Hstr Hwin Hwm pb_get wb_get wb_neI.
  induction n as [|n IH]; intros regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H14 H15 H7 H8 H31
    H6 H5 H17 H16 H29 H30 Hcur1 Hbest Hch Hse Hse1 Hnice0 Hlim Hfuel Hcurs; [destruct (lm_fuel_pos chain ltac:(lia) Hfuel)|].
  cbn [lm_curs] in Hcurs. pose proof (Forall_inv Hcurs) as Hcur. cbn beta in Hcur.
  pose proof (Forall_inv_tail Hcurs) as Hcurs'. clear Hcurs.
  pose proof (trip regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H14 H15 H7 H8 H31
                H6 H5 H17 H16 H29 H30 ltac:(lia) Hbest Hch Hse Hse1 Hnice0 Hlim) as HT.
  cbn [longest_match_loop]. revert HT Hcurs'.
  destruct (longest_match_body (set_match_start ds ms) cur chain best nice limit se1 se)
    as [[[[[[s1 b1] se1'] se'] cur'] ch'] cont].
  intros HT Hcurs'.
  destruct HT as (R1 & m1 & ms1 & Hms1 & HI1 & -> & A11 & A12 & A28 & A8 & A31 & Hb1 & Hse' & Hse1' & Hcur'0 & Hch' & Hfr1).
  destruct cont.
  - specialize (Hch' eq_refl).
    specialize (IH R1 m1 ms1 sv cur' b1 ch' se' se1' nice limit HI1
                  ltac:(via1 Hfr1 H10) A11 A12 A28 ltac:(via1 Hfr1 H14) ltac:(via1 Hfr1 H15) ltac:(via1 Hfr1 H7)
                  A8 A31 ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H5) ltac:(via1 Hfr1 H17) ltac:(via1 Hfr1 H16)
                  ltac:(via1 Hfr1 H29) ltac:(via1 Hfr1 H30)
                  ltac:(lia) Hb1 ltac:(lia) Hse' Hse1' Hnice0 Hlim
                  (lm_fuel_next chain ch' n Hch ltac:(lia) ltac:(lia) Hfuel) Hcurs').
    destruct (longest_match_loop n (set_match_start ds ms1) cur' ch' b1 nice limit se1' se') as [s' best'].
    destruct IH as (R2 & m2 & ms2 & Hms2 & HI2 & -> & B12 & Hb2 & Hfr2).
    exists R2, m2, ms2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
    split; [exact HI2|]. split; [reflexivity|]. split; [exact B12|]. split; [exact Hb2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1, m1, ms1. split; [exact Hms1|]. split; [exact HI1|]. split; [reflexivity|].
    split; [exact A12|]. split; [exact Hb1|]. exact Hfr1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma LINV_init : forall sv, LINV (m_pro sv) (ds_match_start ds) sv.
Proof using HS Hchain Hdisj_spS Hgood Hlook Hmap_S Hmap_sp Hsc Hsp.
  ltac2:(KReplay.run1z (kr_t_Lmatch6_runp ()) [] "#&]ep%1p%2p%3p%4p%5p%6p'2g004Lg00jZS10g00:bS11g001_S12g002DS13O1O1S14Q!s@%:S15Q!s%0!sG&6!s,%7O1S18O1S19O2g00[6S1:g00@@S1;Q14O2S1<g00?dS1=Q1;Q19O2Q1:Q1;g00[RS1>Q14!s<$S1?O2pB1000!s+%Q!sX&!sk$@g00kBS1Ag00k^S1B!s]%f1O3pB0000i202HapB0120Q1@Q1A!sf'!s}/!sC$0!sb$1Q!u4%CO2Q1<!sS'C!tm'Q!th&CO2S1D!th3!t-%!tS%C!tS,!tM7D!tM1g00;@i216__sat2pB2121i22!s6%3!s6$2i23!s6%4!s6$3i24!s6%5!s6$4S1EQ!v%$3nS1Fg00Z6S1Gg00lBS1HO1g00lnS1IQ!s3&mNS1JQ1Ff1O2S1Kg00mlS1LQ1F!sE$nJS1Mg00nnS1N!s;'oYS1Og0108S1PQ1Pg010XS1Qg0118S1RQ1Fg01S?S1S!s1%1cS1TQ1FQ13O2S1Ug019NS1V!sD%@YS1WQ12!s%'!y^&XO1S1YO1S1ZO2S1[O3S1\g012FS1]Q!t%'IdS1^!t%$UQ!sw$!x,$!sr+!sf$_O1S1`O1S1aO1S1bO2S1cO3S1d!sY7!z~$O1S1eO1S1fO2O3O4g012mS1gO7g013MQ!v'&Q1QO2S1hg013of0f2g014ag00WLS1ig00fLS1j!{f$8^S1kQ1ig015;f0f2O2Q1jO3dg015g!tT$;f1O3O4S1li254__ff!xB$5i268__varmap!s8$6i275__wit!s5$7i284__x1!y{$8!sr$k!v=$0E[S1mf0Q!vb%nQ1mg00>lS1of0Q!v$%pQ!u[%!zC$8f0p,2spO1i297__arith!t3$9i2:;liafast_de!tW%:!t7%Q1m!s\$!t5&qQ1mQ1o!s9&!t3$r!t3$S1sO3g020^S1t!s^$q!tu%?IS1ug00@^S1vg00AkS1wp,3memg0288S1xQ!s%4!sF'0<?S1yQ1qO1S1zg029@S1{g00F8S1|Q!s%7g00FW!xV%O1S1}!s1,~g00G6S20f2O1O2O3Q1y!uU,WQ!yc$21O2S22O1S23Q1{Q!s\$HHS24!s\;!yt+!#5~&!t<$25O1S26O2S27O1S28!ss+IZS29!ss;`O1S2:O2S2;O1S2<!s\+JmS2=!tQG!|t+2>!tY'?O1S2@O2S2AO1S2B!s{+L@S2C!s{=!u:%DO1S2EO2S2FO1S2G!sd+MSS2H!sd;eO1S2IO2S2JO1S2K!s\+NfS2L!s\'S2MO3Q!y6$CFS2Ng00DNS2OQ2M!st$1S!}w1!uY$2>O1S2P!w1'O1S2QO2S2RQ1}g02:=S2Sp,2dsO1O5Q1uQ2NQ!sy$f0Q1~Q!xn&!s@0!{<$rQ11Q!ue%TO2S2U!sT$4!sT@!vy$VO2S2W!sT$9!sT?!xL%XO2S2Y!sT$=!t&@!wD$ZO2S2[!sT$C!t&@!z{$\O2S2]!sT$H!sT@YO1S2^O2S2_!sT$L!sT+g00P9S2`!sV$rQ1b!wg$Q!s7$!wW:!s+/!w^/!wh/aO3g002iS2bg000\S2cQ1aO1S2dO1S2eg00RVS2fQ1kg003LQ2bQ2c!tw$O1S2gO1S2h!~u%f0O1g00RoS2iQ!s@%jO3O1S2kQ!sg$Q2hQ!#3\<Q1z!zK%Q20f4!z|&!~K'Q24!s:,!}j&Q29!s:,!}H&Q2=!s:,!|_&Q2C!s:,!|5&Q2H!s:'S2lQ!{n'Q2L!s=%S2mf1O4Q!u8%!#>q$i2;1xpB112;O2!s$7i2<1zpB012<Q1EQ1AQ1FQ1GQ1HO1Q!#>>%Q1KQ!#>&%Q1!#:s,OQ1P!s%$QQ1R!s^$S!#<Q/!#5V$nO3S2oQ!#<{&Q!#<='2T!#;{$Q1gO7Q1hQ1l!#:g$!#:[$!#:R$!#:J1Q1mf0!t#&p!zB$p!sn&!#:61!#:'$!#9t/22Q2UO3Q!#9J$22!su$uQ1vQ!#9;&!xXK3!xX63!xX63!xX63!xX63!xX6!s:+!xU-!s:&S2q!|W&!}C%qQ2RQ1}Q!#4Y8qQ1q!u--!sA0!#4t%4!s@5Q!#43'!sA6Y!uB-!sA2[!uI-!sA2]!uP-!sA2_!uW-5!#3%&q!#3:2qp,1SQ2aO3Q2eQ!}XV5!w~65!w~65!w~65!w~65!w~6!s:&S2r!x%0!s=$S2s!}X4!}S?!}N{6O2S2tO3S2u!}N7V!}N\!t#$v!}N'V!}NJ7Q2W!}N,7!}N9!#5H$2mO3S2w!{e0w!{e@w!{e,4!sA422!xt&!sA4!|$&9!s[7!{e'!sA6!{e'!sA6!{e'!sA6!{e'4!{e/w!{e3w!{ec6!{e66!{e66!{e66!{e66!{e6!s:&S2x!{e0!s=$S2y!{e~!{eM:O2S2zO3S2{!{e7X!{e\!t#$|!{e'X!{eJ;Q2Y!{e,;!{e:r!{e$sO3S2}!{e0}!{e@}!{e,5!sA4!{e+!sA67!x{&!sA4!|$&=!s[7!{e'!sA6!{e'!sA6!{e'5!{e/}!{e3}!{ec7!zB%~O3S30!{k0!s@%31O3S32!{q0!s@&3O3S34!{w0!s@&5O3S36!{}0!s@&7O3S38!|'0!s@&9O3S3:!|-0!s@&;!|-~!|-M@O2S3<O3S3=!|-7Z!|-\!t#$>!|-'Z!|-JAQ2[!|-,A!|-:x!|-$yO3S3?!|-/3?!|-?3?!|-,6!sA4!|-+!sA6!|-'!sA6;!y9&!sA4!|I&C!s[7!|-'!sA6!|-'!sA,`!u/$!|-03?!|-c8!#8m58!#8m58!#8m58!#8m58!#8m5!s:&S3@!{e0!s=$S3A!{e~!{eMEO2S3BO3S3C!{e7\!{e\!t#$D!{e'\!{eJFQ2]!{e,F!{e9!#3U$3;O3S3EO3S3F!yY-E!{h5S3G!sG0!{k+7!sD%H!se1!{n'!sD&I!sD1!{q'!sD&J!sD1!{t'!sD&K!sD1A!yC&!sD&L!sD/!|=&!#66$5!s^1!{z'7!{z/E!{z'S3M!s:+!{}+S3N!|$Z9!z]%OO3S3P!|-0!s@&QO3S3R!|40!s@&SO3S3T!|:0!s@&UO3S3V!|@0!s@&WO3S3X!|F0!s@&YO3S3Z!|I0!s@&[!|I:S3\O2S3]O2S3^!|R~!|R2IO2S3_O3S3`!|R7^O2S3a!|UZ!t&$b!|U'^!|UJJQ2_!|U,J!|U:@!|U$AO3S3c!#9</c!#9<?c!|O,8!sA4!|L+!sA6!|I'!sA6!|F'!sA6!|C'!sA6F!yG&!sA4!|[&L!s@-`!u/$!#9<0c!#9<b:!#9<5:!#9<5:!#9<5:!#9<5:!#9<5!s:+!{n-!s:$!#96Ug01EIS3dQ!#61$!#5n$!#5V$!#5>$!#4~$!#4f$!#4N0!w4,!#4l%e!sD1J!ti&!sD&fQ3!{^$gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2g02;bS3n!zY,3:Q2JQ3;Q!s;08Q2FQ39!s;16Q2AQ37!s;14Q2;Q35!s;12Q27Q33!s;10Q22Q31!s;/!xS'qQ2~g02=6!s@+O2!#3@$p-0!#3C@g018FS3o!#3H6g018jS3p!#3d8!#3{?cg01:1S3qQ1U!#3Q%g01I@!sZ7f3O6S3rO7S3sQ2iQ1P!#5&C!#xC$;O2S3tQ3qQ1\!t3&O8!#4`@i2=4__p!#vg$=!v<'uQ1=Q1bf0!zf$2S3u!#}x&mf1!#uj$3v!#~&/8!s+$=f0Q1=!#ou%?O2!s0$p,3HspO3S3w!#5D-S3xg00j<S3yg01L`S3zQ1~Q3z!t9$mQ1qg017CS3{f0!#9/$|!$$6&bO2S3}O2i2>1n!u0$>S3~!xOJQ!xJ9Q!xE:3r!wABUQ3qg01;?S40!wR-4O2S41Q2cQ18O1O3S42!wY'7S43!xFJ!#:'$\Q3aO3S44Q3qQ!t4%41Q2dO3S45!xWJ!xO2f1Q1!wt$?O2O2S46!w<&3vQ2^O2Q3}!xM<Q1b!#:[$!xM247!xM048g01dZS49Q2gQ2~O2S4:g02>HS4!#9#$!#RF&4<O6Q3yQ!xo'g02?^S4=Q1wQ1qQ!xo&3!xW%g02@mS4>!#8\$g00YVg01G!#jA$FO2S4?g01H`!s6%Q2RQ11Q1XO1S4@O4Q1GQ4?!wV%A!t'%Q1~O1S4B!#?@ed!}10!#>iE=Q1pQ1n!w1$!#>T<=!ub$qO2e!tre!yZ%!#@s+cO3S4C!u$PmQ1n!#AN$4!#J@&!}H$4E!u>EmQ1qQ4BO2S4F!#w>&!sb$GO2eO7Q!xc+4BO3eQ4:Q4<O6O9!~:c!#6FI!#6;$2o!|bW!#5z02!{?$H!|S7Q!#5^14I!{c/!vE&22!{^'2S4J!}E&012>S4K!v'b!#4'P2o!#4'%LQ3qQ!#3uX!#3d'4H!#3d>Q!#3H2MQ!#3C$3!u|$NQ!#3>%!#^D&4O!#3>0!yT&!vY,!#39%Q!#34&Q4AQ22Q!~Jm!y@+!~JK2p!~JG22!~Ji!wy%!~<S2!#Kq$S4PQ!~1I!vq$O2S4QQ!}~1!s?%3eQ4NQ4O!}~~!}~:u!}~f6O2S4R!}~HS!}~77!}~-T!}~0U!}~~!}~6u!}~&V!}~gR!}~PW!}~'3O2S4X!}~'!#i&&4Y!}~97!}~@7!}~ou!}~Sv!}~H7!}~iV!}~Y!#CQ$S4Z!}~K7!}~&[!}~37!}~'XQ4Y!}~~!}~:{!}~f:O2S4\!}~H]!}~7;!}~-^!}~0_!}~~!}~6{!}~&`!}~g\!}~Pa!}~'5O2S4b!}~'!#sh&4c!}~9;!}~@;!}~o{!}~S|!}~H;!}~i`!}~Y|!}~&d!}~K;!}~&e!}~3;!}~'bQ4c!}~~!}~93=!}~f@O2S4f!}~Hg!}~7A!}~-h!}~0i!}~~!}~53=!}~&j!}~gf!}~Pk!}~'7O2S4l!}~'!#~N&4m!}~9A!}~@A!}~n!y@+!}~K3>!}~HA!}~ij!}~X3>!}~&n!}~KA!}~&o!}~3A!}~'lQ4m!}~~!}~:C!}~fEO2S4p!}~Hq!}~7F!}~-r!}~0s!}~~!}~6C!}~&t!}~gp!}~Pu!}~'9O2S4v!}~'!$14&4w!}~9F!}~@F!}~oC!}~SD!}~HF!}~it!}~YD!}~&x!}~KF!}~&y!}~3F!}~'vQ4w!}~~!}~:`!}~fIO2S4z!}~H{!}~7J!}~-|!}~0}!}~~!}~6`!}~&~!}~gz!}~O50!}~';O2S51!}~'!$;r&52!}~9J!}~@J!}~o`!}~Sb!}~HJ!}~i~!}~Yb!}~%53!}~KJ!}~%54!}~3J!}~&51Q52!}~$3dQ3GQ3mg02BAS55Q2OQ3:!$&x2!#{q%!sE&8!sE5FQ39!sE'6!sE5AQ37!sE'4!sE5;Q35!sE'2!sE57Q33!sE'0!sE52Q31!sE%!#|E%!sH3!#|U&CU!#|l&1Sp,1p!sF$p,3HscO5!#5$b!#|[U!#{I%!#|V&Q3rO7!#5nN!$2@2QO2O3S56!~qW!#|9%;!#|9&!#6:/QO2S57!#3%6!#vg%m!$-a&2!#|=%1Sp,2HSO3!z]4;Q2RO2eS58!w8y!#{NC!vS2a!vS%9!}Q$!#{A+!#79N56!ss&4@!ss%:!#7A\!#{8%!$6V%aO2S5!%$}$!wY&mQ57!t6$S5<!#{C@;p,1S!wRA!|9$3{Q1}!#7f$=!sx$eS5>Q3x!xp'q!s8$?!#8#,~Q48Q1=Q4F!sV'@!#uX&!#{e1DoS5AQ1=Q5=!so$S5BQ1=Q3|!xs$!#<1&!#6X,!xw4g025!$9_$JQ1Ff2O2f1g026I!wY$O4S5C!y?Bg02EIS5D!}VU!%%0%!$vq%2S5E!}f1!sc@!yh%!%$p$5EQ1c!$<I'O7S5F!yv+!tgW!yw%!z;&EQ1[O3S5G!teH!s[&GQ3aO3Q3qQ!#35+!$0RE?4__x!w|%?!wv&!xN$f1f0!z_%5;Q1of1Q1b!$7x$S5H!sI%Q5<Q1mf2!$0d$5I!{6,I!#?j$57!y$%!{52?!#;0%!{-%9Hdisj_spSO3S5J!{805AQ!yu%4F!yu&!#}/+=Q58Q5>Q4I!#43&2!zw$K!zo,4KQ4M!se$Q!{='L!#ro&S5M!#@g/!{;+2!uY$N!s]$J!{;LQ!zsDQ!y8q2nO3S5O!y8OO!y8W!y01!xh32!|S$P!xh,P!xhAQ!xO6!w1%Q!xO,!#wX%!xO+S!xO'7!x1$Q!xO-UQ4W!se$[!xO'R!#m@&S5S!xO:7O2S5T!s]$T!xO~!xOctO3S5U!xOOU!xOv6O2S5V!xO,V!xOU!w1%[!xO,!#r%%!xO+]!xO';!x1$W!xO-_Q4a!se$e!xO'X!#gi&S5Y!xO:;O2S5Z!s]$^!xO~!xOczO3S5[!xOO[!xOv:O2S5\!xO,\!xOU!w1%e!xO,!#lR%!xO+g!xO'A!x1$!#u<,4iQ4k!se$o!xO'^!#b:&S5_!xO:AO2S5`!s]$h!xO~!xOb3<O3S5a!xOOa!xOv@O2S5b!xO,b!xOU!w1%o!xO,!#f{%!xO+q!xO'F!x1$c!xO-sQ4u!se$y!xO'd!#\c&S5e!xO:FO2S5f!s]$r!xO~!xOcBO3S5g!xOOg!xOvEO2S5h!xO,h!xOU!w1%y!xO,!#aL%!xO+{!xO'J!x1$i!xO-}Q50!t^$4!xO%!#W1&S5j!xL:JO2S5!~T%|!xL~!xLc_O3S5l!xLOl!xLvIO2S5m!xL,m!xLUk!we&!xL'!#[r&=Q3dQ3HQ3l!#Z&&:!$hr/!#[j2!sB1!#[g0!sB1!#[d0!sB1!#[a0!sB1!#[^0!sB12Q31g02EmS5n!#[`+!sJ03xQ48O7Q5?Q5@Q5KQ!#I[74F!#I[%o!s4$JQ1q!zA8!#Wf<!ytW!$L,$!$BU,!sS@LQ!$XY/!#b8E!uR&DQ2p!yC%4PQ1n!y;&!#b=;5AQ!u}&Q!u}&!#HO/!vf%QQ!#Gr74F!#Gr%p!s4$T!vf~!vf5u!vfIV!vf^v!vf&Z!vfJ!u}%[!vf,!#Ff+!vf%WQ!#F174F!#F1%q!s4$^!vf~!vf5{!vfI`!vf^|!vf&d!vfJ!u}%e!vf,!#D}+!vf%]Q!#DH74F!#DH%r!s4$h!vf~!vf4!$+e,!sS@j!vf]3>!vf&n!vfJ!u}%o!vf,!#C<+!vf%cQ!#B_74F!#B_%s!s4$r!vf~!vf5C!vfIt!vf^D!vf&x!vfJ!u}%y!vf,!#AS+!vf%iQ!#@y74F!#@y%t!s4$|!vf~!vf5`!vfI~!vf^!#Jr%53!vfJ!u}$54!vf+!#?m0IQ3k!#?m+!%%C-!#tY3!sB0!#tV1!sB0!#tS1!sB0!#tP1!sB0!#?m$n!#tM&!sB/4IQ4MO7Q5KQ5L!#;a<Q!#;a%!#Li$TQ22!xi~!xi+L!#;aS!$ag+!xiMP!#;a-2p!xiG!u}%[!u}&!#;a/!vf%!#;a:Q!#;a%v!s4$^!vf~!vf5!#;aN!vfZ!#;a+!vfI!u}%e!vf,!#;a+!vf%!#;a:Q!#;a%w!s4$h!vf~!vf4!#;aO!vfY!#;a,!vfI!u}%o!vf,!#;a+!vf%!#;a:Q!#;a%x!s4$r!vf~!vf5!#;aN!vfZ!#;a+!vfI!u}%y!vf,!#;a+!vf%!#;a:Q!#;a%y!s4$|!vf~!vf5!#;aN!vfZ!#;a+!vfI!u}$54!vf+!#;a0JQ3j!#;a,!%=`,!#;a3!sB0!#;a1!sB0!#;a1!sB0!#;a$n!#;a&!sB/4SQ4WO7Q5QQ5R!#7]<[!#7]%z!s4$^Q27!xM~!xM+V!#7]Tu!xMUZ!#7]/v!xMG!u}%e!u}&!#7]/!vf%!#7]:[!#7]%{!s4$h!vf~!vf4!#7]P!vfX!#7]-!vfH!u}%o!vf,!#7]+!vf%!#7]:[!#7]%|!s4$r!vf~!vf5!#7]O!vfY!#7],!vfH!u}%y!vf,!#7]+!vf%!#7]:[!#7]%}!s4$|!vf~!vf5!#7]O!vfY!#7],!vfH!u}$54!vf+!#7]0KQ3i!#7],!$h@,!#7]3!sB0!#7]1!sB0!#7]$n!#7]&!sB/4]Q4aO7Q5WQ5X!#3Y<e!#3Y%~!#3Y&;!x1~!x1+`!#3YT{!x1Ud!#3Y/|!x1G~!#3Y&;!#3Y3!vf%!#3Y:e!#3Y$60!#3Y&!vf~!vf3!#3YO!vfY!#3Y,!vfG!u}&y!vf,!#3Y+!vf%!#3Y:e!#3Y$61!#3Y&!vf~!vf3!#3YO!vfY!#3Y,!vfH1!#3Y&;!#3Y6LQ3h!#3Y,!%Z6,!#3Y3!sB0!#3Y$n!#3Y&!sB/4gQ4kO7Q5]Q5^!{U=o!{U&2!{U'A!wm~!wm+j!{UT!$q`+!wmMn!{U/3>!wmG2!{U'A!{U4!vf%!{U;o!{U&3!{U'!vf~!vf3!{UO!vfZ!{U,!vfI3!{U'A!{U7eQ3g!{U-!%Tw,!{U'n!{U'!sB/4qQ4uO7!{3$d!wQ=y!wQ&4!wQ'F!wQ~!wQ+t!wQUC!wQUx!wQ0D!wQG4!wQ'F!wQ7fQ3^!w5':!%Y+/Q4{Q50O7!sM$MQ3]g02G@S65Q3:!$`c%2KQ3;Q65Q38!s8'GQ39!s8$6!s8'BQ37!s8$4!s8'<Q35!s8$2!s8'8Q33!s8$0!s8'3Q31Q65!#~L&!s;$1zQ2~p,7Hmap_spO6!s$/!tu$NQ3\!sn$:!$WM%!tq/!s9+!tr,!s9+!ts,!s9+!tt,!s9+!tu,!s9+!tv0!s<'!tw&6!tw$S!tv22eQ2kg02HQS66Q3[Q3ZQ2Kf1Q66Q3YQ3XQ2G!s4&WQ3VQ2B!s4&UQ3TQ2<!s4&SQ3RQ28!s4&QQ3PQ23!s4&!$%{'zf1f0O5!s$/i2@2Hx!yo$@!s+$;O4!s$7Q2_f0O6i2A1H!yd$AQ2]f0O6!s3'[!s3/Y!s3/W!s3/U!s3-1s!s3,g005cg02I_f0O1!$`R+f0O3ei2B2sv!tm$Bo").
Qed.

Lemma ds6p_final : forall m' ms', agree_out LF mem m' -> cell DPImg.psegs m' (S + 176) 4 ms' ->
  ds6p_scalars m' S p (set_match_start ds ms').
Proof using HS Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hsc Hstr Hwm.
  intros m' ms' Hag Hc. unfold ds6p_scalars, ds6p_SIZE in *.
  refine (fields_agree_field DPImg.psegs LF mem m' S ds6p_layout (ds6p_vals ds p S) ds6p_SIZE 28 176 4%nat ms'
           Hsc eq_refl ltac:(vm_compute; reflexivity) ds6p_layout_within Hag _ Hc ltac:(lia)
           ltac:(unfold ds6p_SIZE; lia)).
  unfold LF, ds6p_SIZE. cbn [in_franges]. intros x Hx HxS. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* lm_visited starts with cur, whatever the fuel (         's lm6u1) *)
Lemma lm_visited_hd : forall s cur, exists l, lm_visited s cur = cur :: l.
Proof using .
  intros s cur. unfold lm_visited. cbv zeta.
  match goal with |- exists l, lm_curs ?n _ _ _ _ _ _ _ _ = _ => destruct n; eexists; reflexivity end.
Qed.

Definition lmatch_clob : list reg :=
  [2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 28; 29; 30; 31]%bv.

Theorem longest_match_correct : forall regs cur,
  reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 10 = zw S -> reg_get regs 11 = zw cur ->
  0 <= (if ds_good_match ds <=? ds_prev_length ds
        then Z.shiftr (ds_max_chain_length ds) 2 else ds_max_chain_length ds) ->
  1 <= cur < 2 ^ 31 ->
  Forall (fun c => 0 <= c < strstart) (lm_visited ds cur) ->
  exists regs' mem',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_longest_match) : word) mem s6p_rom) (mkst regs' ra mem' s6p_rom)
    /\ reg_get regs' 10 = zw (snd (longest_match ds cur))
    /\ reg_get regs' 2 = zw sp
    /\ reg_get regs' 8 = reg_get regs 8 /\ reg_get regs' 9 = reg_get regs 9
    /\ reg_get regs' 18 = reg_get regs 18 /\ reg_get regs' 19 = reg_get regs 19
    /\ reg_get regs' 20 = reg_get regs 20 /\ reg_get regs' 21 = reg_get regs 21
    /\ reg_get regs' 22 = reg_get regs 22
    /\ (forall r : reg, reg_in r lmatch_clob = false -> getr regs' r = getr regs r)
    /\ ds6p_scalars mem' S p (fst (longest_match ds cur))
    /\ agree_out [(sp - 64, 64); (S + 176, 4)] mem mem'
    /\ (forall x, mem x <> None -> mem' x <> None).
Proof.
  intros regs cur H1 H2 H10 H11 Hch1 Hcur Hvis.
  change (getr regs 1 = ra) in H1. change (getr regs 2 = zw sp) in H2.
  change (getr regs 10 = zw S) in H10. change (getr regs 11 = zw cur) in H11.
  assert (Hst1 : 1 <= strstart).
  { destruct (lm_visited_hd ds cur) as [lv Elv]. pose proof Hvis as Hv. rewrite Elv in Hv.
    apply Forall_inv in Hv. cbn beta in Hv. lia. }
  destruct (prologue_step regs cur H10 H11 H2 ltac:(lia) Hst1)
    as (R1 & Hms1 & A12 & A13 & A14 & A15 & A16 & A17 & A5 & A6 & A7 & A28 & A29 & A30 & A31 & A8 & A2 & Hfr1).
  pose proof (LINV_init (sv_of regs)) as HI1.
  unfold lm_visited, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL in Hvis. cbv zeta in Hvis.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) in Hvis by lia.
  unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) by lia.
  set (chain := if ds_good_match ds <=? ds_prev_length ds
                then Z.shiftr (ds_max_chain_length ds) 2 else ds_max_chain_length ds) in *.
  set (nice := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds) in *.
  set (limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0) in *.
  assert (Hchain' : 0 <= chain < 2 ^ 31).
  { subst chain. destruct (ds_good_match ds <=? ds_prev_length ds); [|lia].
    rewrite Z.shiftr_div_pow2 in * by lia. split; [exact Hch1|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hnice' : 0 <= nice <= 258) by (subst nice; destruct (Z.ltb_spec (ds_lookahead ds) (ds_nice_match ds)); lia).
  assert (Hlim' : 0 <= limit < 2 ^ 31) by (subst limit; destruct (Z.ltb_spec (ds_w_size ds - 262) strstart); lia).
  pose proof (Hwb (strstart + ds_prev_length ds) ltac:(lia)) as Hse.
  pose proof (Hwb (strstart + ds_prev_length ds - 1) ltac:(lia)) as Hse1.
  pose proof (chain_loop (lm_fuel chain) R1 _ (ds_match_start ds) _ cur (ds_prev_length ds) chain
                (arr_get w (strstart + ds_prev_length ds)) (arr_get w (strstart + ds_prev_length ds - 1))
                nice limit HI1
                ltac:(via1 Hfr1 H10) ltac:(via1 Hfr1 H11) A12 ltac:(rewrite szwrap32_small by lia; exact A28) A14 A15 A7 A8 A31 A6 A5 A17 A16 A29 A30
                ltac:(lia) Hpl ltac:(lia) Hse Hse1 Hnice' Hlim' (lm_fuel_ge chain ltac:(lia))) as HL.
  rewrite (set_ms_self ds) in HL. specialize (HL Hvis).
  rewrite lm_trips_fuel.
  destruct (longest_match_loop (lm_fuel chain) ds cur chain (ds_prev_length ds) nice limit
              (arr_get w (strstart + ds_prev_length ds - 1)) (arr_get w (strstart + ds_prev_length ds)))
    as [s' best'].
  destruct HL as (R2 & m2 & ms2 & Hms2 & HI2 & Es' & B12 & Hb2 & Hfr2).
  destruct (exit_step R2 m2 ms2 (sv_of regs) best' HI2 (sv_of_ok regs) B12 ltac:(via1 Hfr2 A13)
              ltac:(via1 Hfr2 A2) ltac:(via2 Hfr2 Hfr1 H1) ltac:(lia))
    as (R3 & Hms3 & C10 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C2 & Hfr3).
  exists R3, m2. rewrite Es'. rewrite !sms_lookahead.
  split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]] |].
  split.
  { change (reg_get R3 10) with (getr R3 10). rewrite C10.
    destruct (best' <=? ds_lookahead ds); reflexivity. }
  split; [exact C2|].
  unfold sv_of in C8, C9, C18, C19, C20, C21, C22; cbn [v8 v9 v18 v19 v20 v21 v22] in C8, C9, C18, C19, C20, C21, C22.
  rewrite zw_u in C8, C9, C18, C19, C20, C21, C22.
  split; [exact C8|]. split; [exact C9|]. split; [exact C18|]. split; [exact C19|].
  split; [exact C20|]. split; [exact C21|]. split; [exact C22|].
  split.
  { intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
  destruct HI2 as (Hag2 & Hcms2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hgr2).
  split.
  { replace (fst (if best' <=? ds_lookahead ds then (set_match_start ds ms2, best')
                  else (set_match_start ds ms2, ds_lookahead ds))) with (set_match_start ds ms2)
      by (destruct (best' <=? ds_lookahead ds); reflexivity).
    apply ds6p_final; assumption. }
  split; [exact Hag2 | exact Hgr2].
Qed.

End Walk.

(* [comment removed for export] *)
End FXG.
