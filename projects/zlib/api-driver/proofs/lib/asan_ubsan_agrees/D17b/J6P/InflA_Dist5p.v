(*         TRIAL            (ZI_INFLATE_P converter route): J6S/InflA_Dist5 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase InflateInvTab.   (* [comment removed for export] *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p InflArmLib6p InflArmLib6bp InflNeed6p InflA_Match2p InflA_Distext2p InflA_Distext3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflDec6p InflA_Dist1p InflA_Dist2p InflA_Dist3p InflA_Dist4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
#[local] Transparent bkv sbv.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition dist_after1 (s0 : inflate_state) (last : Z) : AM unit :=
  (do here <- (if Z.land (code_op last) 240 =? 0 then
                 let last' := last in
                 do here <- DECODE2 (is_distcode s0) last' ;
                 DROPBITS (code_bits last') ;; add_back ivar_16 (code_bits last') ;; aret here
               else aret last) ;
   DROPBITS (code_bits here) ;; add_back ivar_16 (code_bits here) ;;
   if negb (Z.land (code_op here) 64 =? 0) then go_bad MSG_invalid_distance_code
   else us (fun s => iset_extra (iset_offset s (code_val here)) (Z.land (code_op here) 15)) ;; set_mode DISTEXT ;; arm_DISTEXT ivar_16)%am.

Lemma arm_DIST_dec1 : forall s c r,
  arm_DIST ivar_16 (mkW s c r)
  = match DECODE1 (is_distcode s) (is_distbits s) (mkW s c r) with
    | ARun last w1 => dist_after1 s last w1 | ALeave w1 => ALeave w1 | ARet rc w1 => ARet rc w1 end.
Proof. intros s c r. unfold arm_DIST. mstep1 (@gs_eq inflate_state). rewrite abind_run. reflexivity. Qed.

Lemma dist_after1_term : forall s last c r,
  (Z.land (code_op last) 240 =? 0) = false -> dist_after1 s last (mkW s c r) = dist_res last (is_back s) s c r.
Proof.
  intros s last c r E240. unfold dist_after1. rewrite E240. mstep1 (@aret_eq Z).
  mstep1 DROPBITS_eq. rewrite abind_run, add_back_eq. cbn [iv_aux ivar_16 bkv].
  unfold dist_res, rdrop. destruct (negb (Z.land (code_op last) 64 =? 0)).
  - rewrite go_bad_eq. irnorm. reflexivity.
  - mstep1 us_eq. mstep1 set_mode_eq. irnorm. reflexivity.
Qed.

Lemma dist_after1_link : forall s last c r here r2,
  (Z.land (code_op last) 240 =? 0) = true ->
  DECODE2 (is_distcode s) last (mkW s c r) = ARun here (mkW s c r2) ->
  dist_after1 s last (mkW s c r) = dist_res here (is_back s + code_bits last) s c (rdrop r2 (code_bits last)).
Proof.
  intros s last c r here r2 E240 HD2. unfold dist_after1. rewrite E240. rewrite abind_run. rewrite abind_run, HD2.
  mstep1 DROPBITS_eq. rewrite abind_run, add_back_eq. cbn [iv_aux ivar_16 bkv]. rewrite aret_eq.
  mstep1 DROPBITS_eq. rewrite abind_run, add_back_eq. cbn [iv_aux ivar_16 bkv is_back iset_back].
  unfold dist_res, rdrop. irnorm. rewrite iset_back_back, swrap32_add_l.
  destruct (negb (Z.land (code_op here) 64 =? 0)).
  - rewrite go_bad_eq. cbn [is_back iset_back]. reflexivity.
  - mstep1 us_eq. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma dist_after1_leave2 : forall s last c r w2,
  (Z.land (code_op last) 240 =? 0) = true ->
  DECODE2 (is_distcode s) last (mkW s c r) = ALeave w2 -> dist_after1 s last (mkW s c r) = ALeave w2.
Proof. intros s last c r w2 E240 HD2. unfold dist_after1. rewrite E240. rewrite abind_run. rewrite abind_run, HD2. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ilDQ : cfg := ilSx [(addr! (AddrP.f_inflate + 0x1808)); (addr! (AddrP.f_inflate + 0x17dc)); (addr! (AddrP.f_inflate + 0x177c))] [].

Section DistQ.
  Variable v : icv.
  Hypothesis C : ictx v.

  Ltac open_dfacts HD :=
    destruct HD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & (ext & TD & Hext) & Hofs).

  (* [comment removed for export] *)
  Definition qpins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (10, EVar 34%nat); (11, EVar 35%nat); (22, EAdd (EVar 33%nat) (ELit 168));
     (31, ELit (-16180)); (29, ELit 30); (25, ELit AddrP.a_inflate_1); (20, ELit 16209);
     (19, EAdd (EVar 37%nat) (EVar 38%nat)); (1, EVar 39%nat); (23, EVar 40%nat);
     (13, EVar 41%nat); (12, EVar 36%nat); (26, EAdd (EVar 43%nat) (EVar 44%nat));
     (17, EVar 45%nat); (15, EVar 46%nat); (16, EVar 47%nat); (14, EVar 48%nat)].
  Definition qvb : list (nat * Z) :=
    [(45%nat, 2 ^ 15); (46%nat, 2 ^ 63); (47%nat, 2 ^ 63); (48%nat, 16); (49%nat, 256); (50%nat, 65536); (51%nat, 2 ^ 32); (52%nat, 256)].

  (* [comment removed for export] *)
  Lemma dist_Q_term : forall s c r R M b0 h0 n0,
    is_mode s = DIST -> dist_facts v s c -> RINV (cv_NI v) (cv_NO v) r ->
    let last := dent1 s (ir_hold r) in
    code_bits last <= ir_bits r -> term_ok DISTS (is_distbits s) last = true -> 16 <= code_op last ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> DJE v s b0 h0 n0 r R ->
    exists R' M' pc',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1724))) M s6p_rom) (mkst R' (Z_to_bv 64 pc') M' s6p_rom)
      /\ arm_post v (mkW s c r) M (dist_res last (is_back s) s c r) R' M' pc'.
  Proof.
    intros s c r R M b0 h0 n0 Hmode HD RI last Hlb TM O16 HM HRC HX HJ. pose proof HD as HD0. open_dfacts HD.
    pose proof HJ as X. unfold DJE, DK in X.
    destruct X as ((HF & G18 & G1 & G23 & G9 & G26 & G17 & G15) & G22 & G12 & G27 & G13 & G16 & G14). open_fix HF.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. pose proof RI as RI0. open_rinv RI. pose proof CI as CI'. open_cinv CI. open_frame Mfr. unfold mapped in *.
    pose proof (tab_ok_root _ _ _ _ TD) as (Rt1 & Rt2 & Rt3).
    pose proof (ctab6p_range v (is_distcode s) C Hofs) as [HA0 HA1].
    pose proof (ctab6p_cells v s c r M (is_distcode s) C HM Hofs) as TAB.
    pose proof (ones_range15 (is_distbits s) Rt1) as Hones.
    pose proof (BITSv_bound (ir_hold r) (is_distbits s) ltac:(lia)) as HJ1.
    pose proof (code_bits_range last) as Hcb. pose proof (code_op_range last) as Hop. pose proof (code_val_range last) as Hval.
    pose proof (is6p_back_h _ _ _ _ Msc) as C7148.
    assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    destruct (term_ok_DISTS _ _ TM) as (Bh & _).
    l1sx_armP (@nil (Z * expr)) ilDQ 12%nat [true]
      [RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EAdd (EVar 33%nat) (ELit 7160)); RVal (EVar 51%nat)] qpins qvb v r
      [Z.ones (is_distbits s); ctab6p v (is_distcode s); ctab6p v (is_distcode s) + 4 * BITSv (ir_hold r) (is_distbits s); code_bits last;
       code_op last; code_val last; is_back s mod 2 ^ 32] NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x1724))) M s6p_rom) R1 HR1 Hfr1 Hms1.
    5: l1sx_ob_sok.
    4: l1sx_cut_fb.
    6: l1sx_go.
    5: l1sx_go.
    4: l1sx_go.
    3: l1sx_cut_vb.
    31-44: l1sx_go.
    17-30: l1sx_go.
    3-16: l1sx_go.
    2: l1sx_ob_pins.
    1: l1sx_cut_sc.
    4-5: l1sx_go.
    2-3: l1sx_go.
    1: l1sx_go.
    6: try arm_side.
    5: try arm_side.
    4: try arm_side.
    3: try arm_side.
    2: try arm_side.
    1: try arm_side.
    1-2: subst last; unfold dent1; tab_read TAB (BITSv (ir_hold r) (is_distbits s)); clear - HJ1 Rt2 Hext; lia.
    symex_reg HR1 (15%bv : reg) as Q15. rewrite (szwrap32_of_mod32 (is_back s) Hback) in Q15.
    symex_reg HR1 (18%bv : reg) as Q9. symex_reg HR1 (6%bv : reg) as Q6. symex_reg HR1 (16%bv : reg) as Q16'.
    assert (HFR : FREG v s r last (is_back s) R1).
    { unfold FREG. split; [apply (LFIX_frame v R R1 _ HF Hfr1); reflexivity|].
      regs_via Hfr1; first [exact Q15 | exact Q9 | exact Q6 | exact Q16' | match goal with |- ?G => idtac "FREG1 LEFT" G end]. }
    destruct (dist_fin v C s c r R1 M last (is_back s) (is_distbits s) Hmode HD0 RI0 TM Hlb HM HRC HX HFR) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; by_run Hms1 | exact HPOST].
  Qed.
End DistQ.
End FXG.
