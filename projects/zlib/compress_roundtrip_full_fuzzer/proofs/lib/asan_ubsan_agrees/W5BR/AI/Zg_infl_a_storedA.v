(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                             md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                           md5                                 ; global table                    (2 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_storedA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (6) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_storedA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_storedA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb e7f888bb40df20ddbcf6695cc5bce66a *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TYPE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_STORED.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_COPY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_checkA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.BI.Z_infl_a_copydefA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_storedA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.
Local Notation pullr := RefInflateArmLib.pullr.

Definition PC_STORED_J : Z := 0xa1ea8.
Definition PC_STORED_P : Z := 0xa19c0.

Section A_STORED.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition copy_coreG (flush : Z) : Prop := forall X s c r Σ PMc q ms,
  vmgrow_stable PMc -> mat_stable PMc ->
  ILOOPh RT X (mkW s c r) Σ PC_COPY q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> WINV (mkW s c r) -> ATY s -> PATG X (mkW s c r) -> is_mode s = COPY -> ix_flush X = flush ->
  cps bsegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' 0 /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ RT X Σ' (arm_COPY (mkW s c r)) ms' /\ PATG X (wof (arm_COPY (mkW s c r)))) cf).

Lemma arm_COPY_okG : forall flush, copy_coreG flush -> arm_cpsJg RT flush COPY PC_COPY arm_COPY 0.
Proof.
  intros flush CORE X [s c r] Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM _.
  unfold arm_entry in HL. destruct (ILOOPh_of_ILOOP RT X _ Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  exact (CORE X s c r Σ PMc q ms FDO MST HK HH XO HS HW HT HP HM EF).
Qed.

Lemma arm_COPY__eqA : forall s c r, arm_COPY_ (mkW s c r) = arm_COPY (mkW (iset_mode s COPY) c r).
Proof. intros s c r. unfold arm_COPY_. rewrite abind_run, set_mode_eq. reflexivity. Qed.

Lemma copyA__pre : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_COPY_ q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (iset_mode s COPY) c r) Σ PC_COPY q' ms' /\ hhome X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP.
  destruct HL as (m & -> & HMEM & HA).
  unfold hhome in HQ. hred_in HQ. destruct HQ as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _ & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_COPY_.

  zs. zs. zs. if_true. zs. zs.
  pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO. zs. clear XOS XIS XSEP.
  unfold hide in RH.
  apply evt_done. eexists. split.
  { eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]. unfold COPY. ck_close_imem RT AF m c. }
  unfold hhome; hred; repeat split; reflexivity.
Qed.

Lemma arm_COPY__okG : forall flush, copy_coreG flush -> arm_cpsJg RT flush COPY_ PC_COPY_ arm_COPY_ 0.
Proof.
  intros flush CORE X [s c r] Σ PMc x11 x12 ms0 FDO MST EF HL XO HS HW HT HP HM _. cbn [w_s] in HM, HT. rewrite arm_COPY__eqA.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in HCORE, HREGS, HMF, HWF, HWB.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB & PBK).
  cbn [w_s w_c w_r] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (HW1 : WINV (mkW (iset_mode s COPY) c r)).
  { unfold WINV. cbn [w_s w_c w_r]. split; [exact HCORE|]. split; [exact HREGS|].
    rewrite HM in HMF, HWF. unfold MF, WF in *. cbn in HMF, HWF |- *. split; [exact HMF|]. split; [exact HWF| exact HWB]. }
  assert (HP1 : PATG X (mkW (iset_mode s COPY) c r)).
  { eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold COPY, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep]. exact Pisr. }
  unfold arm_entry in HL. destruct (ILOOPh_of_ILOOP RT X _ Σ _ _ _ _ _ _ ms0 HL) as (q & HK & _ & _ & _ & _ & _ & HH). cbn [w_r] in HH.
  intros T cf Hcf Hk.
  pose proof (copyA__pre X s c r Σ q ms0 HK HH XO HS HREGS HP) as W. to_cps RT AF W cf Hcf Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (q1 & HK1 & HH1) & Hc1'). clear Hc1.
  exact (CORE X (iset_mode s COPY) c r Σ PMc q1 ms1 FDO MST HK1 HH1 XO HS HW1 HT HP1 eq_refl EF T cf1 Hc1' Hk).
Qed.

Lemma land24 : forall b, 0 <= b < 32 -> Z.land b 24 = b - Z.land b 7.
Proof.
  intros b Hb. destruct b as [|p|p]; [reflexivity| |lia].
  do 5 (destruct p as [p|p|]; try lia; try reflexivity).
Qed.
Lemma lxor_swap_eq : forall a b m, Z.lxor b a = m <-> a = Z.lxor b m.
Proof.
  intros a b m. split; intros H.
  - rewrite <- H. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
  - rewrite H. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
Qed.
Lemma lxor_lt_pow2 : forall a b n, 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> 0 <= n -> 0 <= Z.lxor a b < 2 ^ n.
Proof.
  intros a b n Ha Hb Hn. assert (NN : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia). split; [exact NN|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|NZ]; [rewrite E; apply Z.pow_pos_nonneg; lia|].
  assert (LA : Z.log2 a < n). { destruct (Z.eq_dec a 0) as [->|Na]; [|apply Z.log2_lt_pow2; lia]. cbn. destruct (Z.eq_dec n 0) as [->|]; [|lia]. exfalso. change (2 ^ 0) with 1 in *. assert (b = 0) by lia. subst. apply NZ. reflexivity. }
  assert (LB : Z.log2 b < n). { destruct (Z.eq_dec b 0) as [->|Nb]; [|apply Z.log2_lt_pow2; lia]. cbn. destruct (Z.eq_dec n 0) as [->|]; [|lia]. exfalso. change (2 ^ 0) with 1 in *. assert (a = 0) by lia. subst. apply NZ. reflexivity. }
  apply Z.log2_lt_pow2; [lia|]. eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|]. apply Z.max_lub_lt; assumption.
Qed.

Definition PC_STORED_NB : Z := 0xa1994.

Definition STN (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h11 q = wz (il_NI (ix_L X) + ir_next r1) /\ h16 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ h17 q = wz (ir_bits r1) /\ h7 q = wz (ir_bits r1) /\ h14 q = wz (ir_bits r1)
  /\ h12 q = wz (ir_have r1) /\ h10 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1) /\ h1 q = wz (ix_Fr X).

Definition STQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h13 q = wz (il_NI (ix_L X) + ir_next r1) /\ h12 q = wz (ir_have r1) /\ h7 q = wz (ir_bits r1) /\ h23 q = wz (ir_hold r1) /\ h1 q = wz (ix_Fr X).

Definition STL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h10 q = wz (ir_have r0) /\ h14 q = wz (ir_bits r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h16 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h17 q = wz (ir_bits r) /\ h7 q = wz (ir_bits r) /\ h12 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

Lemma storedG_loop : forall f X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_STORED_NB q ms -> STL X r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  PATG X (mkW s c r) ->
  ir_bits r < 32 -> 32 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS_k f 32 (mkW s c r)) PC_STORED_J (STQ X)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 HP HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (Pw & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pw, Pwin.
  apply (id : _ -> hide _) in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold STL in HQ. hred_in HQ.
  destruct HQ as (E1 & E10 & E14 & E11 & E16 & E17 & E7 & E12 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.

  pose proof (munch_refl [(ix_spb X, ix_spb X + 568)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (WCF : wclient [(ix_spb X, ix_spb X + 568)] (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X))
    by (intros lo hi x [E|[]] Hx; exact (wclient_Wf RT X Σ XO HS lo hi x (or_introl E) Hx)).
  assert (AM : forall m', munch [(ix_spb X, ix_spb X + 568)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ix_spb X, ix_spb X + 568)] (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact WCF]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_STORED_NB.
  zs. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f 32 s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_zx32 (ir_have r0)) by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|].
      rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
      replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)]. ck_close_imeml RT AF m c. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  pose proof (Zg_infl_defs.pulled_eqs r0 (pullr c r) HPL01) as (Qp1 & Ql1 & Qi1 & Qo1 & Qr1).
  apply (id : _ -> hide _) in RH.
  zs. zs. zs. br_true. zs.
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y13 y17 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 y13 x14 x15 x16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_STORED_P) fc rv mm ro)) end).
  { intros y13 y17. unfold PC_STORED_P. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.

    zs. zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite ?swrap32_small by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. unfold hide in RH.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold STL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact (PATG_pulledA X s c r (pullr c r) HP HPL1)
                 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 32 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 32 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [| exact HA].
         eapply IMEMK_regs; [apply IMEMK_of_IMEM; exact HMEM| exact Qi1| exact Qo1| exact Qr1| exact Qp1| exact Ql1].
      -- unfold hide in RH. unfold STQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma storedG_nb : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_STORED_NB q ms -> STN X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> ir_bits r <= 31 ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_STORED_J (STQ X)) ms.
Proof.
  intros X s c r Σ q ms HL HQ XO HS HREGS HP HB31.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & _).
  unfold STN in HQ. destruct HQ as (E11 & E16 & E17 & E7 & E14 & E12 & E10 & E23 & E1).
  rewrite Zg_infl_defs.NB_top.
  apply (storedG_loop 8%nat X s c r r Σ q ms HL);
    [ unfold STL; repeat split; assumption
    | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | rewrite Pin in Rnh; lia | lia | exact HP | lia
    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Lemma storedA_bb : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_STORED x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r ->
  evt bsegs (fun ms' => exists q',
        (ir_bits (bb_r r) <= 31 /\ ILOOPh RT X (mkW s c (bb_r r)) Σ PC_STORED_NB q' ms' /\ STN X (bb_r r) q')
     \/ (32 <= ir_bits (bb_r r) /\ ILOOPk RT X (mkW s c (bb_r r)) Σ PC_STORED_J q' ms' /\ STQ X (bb_r r) q')) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS.
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct (bb_r_facts r ltac:(lia) RH) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  pose proof (land7_le (ir_bits r) ltac:(lia)) as R7.
  assert (HMI : IMEM X (mkW s c (bb_r r)) m) by (eapply IMEM_regs; [exact HMEM| assumption..]).
  assert (HMK : IMEMK X (mkW s c (bb_r r)) m) by (exact (IMEMK_of_IMEM _ _ _ HMI)).
  apply (id : _ -> hide _) in RH. clear B11.
  ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  zhide.
  unfold PC_STORED. zs. zs. zs. rewrite (land63_small (Z.land (ir_bits r) 7)) by lia. zs. br_cases K.
  -
    zs. rewrite land_m8_u64 by lia. zs. zs.
    apply evt_done. eexists. right. split; [rewrite B10; lia|]. split.
    { eapply ILOOPk_intro; try reflexivity; [exact HMK| exact HA]. }
    unfold STQ. hred. rewrite B1, B2, B8, B9. repeat split; reflexivity.
  -
    zs. rewrite land24 by lia. zs. zs. zs. zs. zs. zs.
    apply evt_done. eexists. left. split; [rewrite B10; lia|]. split.
    { eapply ILOOPh_intro; try reflexivity; [exact HMI| exact HA]. }
    unfold STN. hred. rewrite B1, B2, B8, B9. repeat split; reflexivity.
Qed.

Lemma storedA_tail_bad : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_STORED_J q ms -> STQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) ->
  Z.land (ir_hold r) 65535 <> Z.lxor (Z.shiftr (ir_hold r) 16) 65535 ->
  evt bsegs (IPOST RT X Σ (ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP NEQ.
  destruct HL as (m & -> & HMEM & HA).
  unfold STQ in HQ. hred_in HQ. destruct HQ as (E13 & E12 & E7 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _ & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RX : 0 <= Z.lxor (Z.shiftr (ir_hold r) 16) (Z.land (ir_hold r) 65535) < 2 ^ 64).
  { apply lxor_lt_pow2; [| |lia].
    - rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536. change (2 ^ 64) with 18446744073709551616 in *. Z.to_euclidean_division_equations. lia.
    - change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (ir_hold r) (2 ^ 16) ltac:(lia)) as Q. change (2 ^ 16) with 65536 in Q. change (2 ^ 64) with 18446744073709551616. lia. }
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ck_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ck_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ck_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (ck_W_client RT X Σ XO HS)]. }
  unfold ck_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_STORED_J. zs. zs. zs. zs. zs. zs. zs. if_cases K; br_norm K; [|exfalso; apply NEQ; apply lxor_swap_eq; exact K]. clear K.

  zs. zs. zs. zs. zs. zs. if_true. zs. zs.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO.
  zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs. clear SEPNI SEPNO XOS XIS XSEP. zs.
  unfold hide in RH.
  apply evt_done. cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity.
  all: lazymatch goal with |- ART _ _ _ => exact (AM _ MU WM) | |- IMEM _ _ _ => idtac | |- _ => reflexivity end.
  unfold BAD. ck_close_imem RT AF m c.
Qed.

Lemma storedA_tail_ok : forall flush X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_STORED_J q ms -> STQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> ix_flush X = flush -> 0 <= flush <= 6 -> flush <> 6 ->   (* [F] *)
  Z.land (ir_hold r) 65535 = Z.lxor (Z.shiftr (ir_hold r) 16) 65535 ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (iset_mode (iset_length s (Z.land (wrap32 (ir_hold r)) 65535)) COPY_) c (irset_bits (irset_hold r 0) 0)) Σ PC_COPY_ q' ms'
                         /\ hhome X (irset_bits (irset_hold r 0) 0) q') ms.
Proof.
  intros flush X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP EF RF R6 EQ.
  destruct HL as (m & -> & HMEM & HA).
  unfold STQ in HQ. hred_in HQ. destruct HQ as (E13 & E12 & E7 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _ & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RX : 0 <= Z.lxor (Z.shiftr (ir_hold r) 16) (Z.land (ir_hold r) 65535) < 2 ^ 64).
  { rewrite (proj2 (lxor_swap_eq _ _ 65535) EQ). lia. }
  assert (E16 : Z.land (ir_hold r) 65535 = Z.land (wrap32 (ir_hold r)) 65535).
  { rewrite land16_wrap32 by lia. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. }
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_STORED_J. zs. zs. zs. zs. zs. zs. zs. if_cases K; br_norm K; [exfalso; apply K; apply lxor_swap_eq; exact EQ|]. clear K.

  zs. zs. zs. zs. if_true. zs.
  pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO.
  zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs. clear XOS XIS XSEP. zs. zs. br_cases K; [clear K| exfalso; clear - K RF R6; lia].
  rewrite E16 in GA. unfold hide in RH.
  apply evt_done. eexists. split.
  { eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]. unfold COPY_. ck_close_imem RT AF m c. }
  unfold hhome; hred; ired; repeat split; reflexivity.
Qed.

(* [F] unit-d            (r9b's storedA_tail_trees on RT-both): at Z_TREES the STORED tail leaves after INITBITS and
   mode COPY_. The walk is storedA_tail_ok's up to `bne flush, 6` at        , which falls through to           (sd a3,
   536(s1); mv a7, a2; mv t0, s8; ld s6, 272(s1);          ), then        ..        to PC_LEAVE        . *)
Lemma storedA_tail_trees : forall flush X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_STORED_J q ms -> STQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> ix_flush X = flush -> flush = 6 ->
  Z.land (ir_hold r) 65535 = Z.lxor (Z.shiftr (ir_hold r) 16) 65535 ->
  evt bsegs (ILEAVE RT X (mkW (iset_mode (iset_length s (Z.land (wrap32 (ir_hold r)) 65535)) COPY_) c (irset_bits (irset_hold r 0) 0)) Σ) ms.
Proof.
  intros flush X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP EF E6 EQ.
  destruct HL as (m & -> & HMEM & HA).
  unfold STQ in HQ. hred_in HQ. destruct HQ as (E13 & E12 & E7 & E23 & E1). subst. hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pw, Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  assert (HWBl : is_window_blk s <> None -> is_wbits s = ix_wb X) by (intros _; exact Pwb).   (* itr_groupsA's iwin link *)
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & _ & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RX : 0 <= Z.lxor (Z.shiftr (ir_hold r) 16) (Z.land (ir_hold r) 65535) < 2 ^ 64).
  { rewrite (proj2 (lxor_swap_eq _ _ 65535) EQ). lia. }
  assert (E16 : Z.land (ir_hold r) 65535 = Z.land (wrap32 (ir_hold r)) 65535).
  { rewrite land16_wrap32 by lia. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. }
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_STORED_J. zs. zs. zs. zs. zs. zs. zs. if_cases K; br_norm K; [exfalso; apply K; apply lxor_swap_eq; exact EQ|]. clear K.

  zs. zs. zs. zs. if_true. zs.
  pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS. unfold apart in XOS, XIS. ix_sepS XO.
  zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. zs. zs. zs. clear XOS XIS XSEP. zs. zs. br_cases K; [exfalso; clear - K E6; lia| clear K].
  zs. zs. zs. zs. zs. zs.
  zs. zs. zs. if_true.
  rewrite E16 in GA. unfold hide in RH.
  apply evt_done.
  eapply ILEAVE_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
  unfold COPY_. ck_close_imeml RT AF m c.
Qed.

Lemma za_same_refl0 : forall Σ, za_same RT Σ Σ 0.
Proof. intros Σ. unfold za_same. repeat split; try reflexivity; first [lia | exact (fun _ h => h)]. Qed.

Lemma arm_STORED_okG : forall flush, copy_coreG flush -> 0 <= flush <= 6 -> arm_cpsJg RT flush STORED PC_STORED (arm_STORED ivar_ref flush) 0.   (* [F] *)
Proof.
  intros flush CCORE RF X [s c r] Σ PMc x11 x12 ms0 FDO MST EF HL XO HS HW HT HP HM _. cbn [w_s] in HM, HT.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in HCORE, HREGS, HMF, HWF, HWB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POB & PBK).
  cbn [w_s w_c w_r] in Pw, Pwb, Phd, Pfl, Pgz, Pwin, Pin, Pin1, Pout, Pout1, Pisr, POB.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  destruct (bb_r_facts r ltac:(lia) RH) as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  pose proof (land7_le (ir_bits r) ltac:(lia)) as R7.
  assert (HREGSb : REGS c (bb_r r)).
  { unfold REGS, HB. rewrite B1, B2, B3, B4. split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [split; [rewrite B8; lia| exact B11]|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (HPb : PATG X (mkW s c (bb_r r))) by (eapply PATG_regs; [exact HP| assumption..]).
  intros T cf Hcf Hk.

  assert (JOIN : forall cf1 r1 q1, NEEDBITS 32 (mkW s c (bb_r r)) = ARun tt (mkW s c r1) ->
            STQ X r1 q1 -> ASTA RT Σ PMc (ILOOPk RT X (mkW s c r1) Σ PC_STORED_J q1) cf1 -> realizes bsegs cf1 T).
  { intros cf1 r1 q1 EN HQ1 Hc1.
    rewrite (arm_STORED_run flush s c r r1 EN) in Hk.
    destruct (Zg_infl_defs.NBG_run_facts c 32 s (bb_r r) r1 HREGSb ltac:(lia) EN) as (HREGS1 & HPL & _).
    destruct HPL as (k & _ & _ & _ & _ & _ & _ & _ & EPUT & ELEFT & _ & EOUT & _).
    assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HPb| assumption..]).
    destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & HJ & Hc1'). clear Hc1.
    pose proof HREGS1 as (Rn1 & Rh1 & Rnh1 & Rp1 & Rl1 & Rpl1 & [RB1 RH1] & Rin1 & Rli1 & Rlo1).
    assert (RH64' : 0 <= ir_hold r1 < 2^64).
    { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH1)|]. apply Z.pow_le_mono_r; lia. }
    unfold st_tail in Hk.
    destruct (Z.eqb_spec (Z.land (ir_hold r1) 65535) (Z.lxor (Z.shiftr (ir_hold r1) 16) 65535)) as [EQ|NEQ]; cbn [negb] in Hk.
    - (* [F] unit-d            (r9b's route W): Z_TREES leaves here (storedA_tail_trees) *)
      destruct (Z.eq_dec flush 6) as [E6|N6].
      { replace (flush =? Z_TREES) with true in Hk by (symmetry; apply Z.eqb_eq; unfold Z_TREES; lia).
        pose proof (storedA_tail_trees flush X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 EF E6 EQ) as W. to_cps RT AF W cf1 Hc1' Σ MST. intros cf2 Hc2.
        apply Hk. exists Σ. split; [apply za_same_refl0|]. eapply ASTA_conseq; [exact Hc2|]. intros ms2 H2.
        split; [exact (IPOSTJ_of_IPOST RT X Σ _ (ALeave _) ms2 H2)|].
        cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold COPY_, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep]. exact Pisr. }
      replace (flush =? Z_TREES) with false in Hk by (symmetry; apply Z.eqb_neq; unfold Z_TREES; lia).
      rewrite arm_COPY__eqA in Hk.
      assert (RL16 : 0 <= Z.land (wrap32 (ir_hold r1)) 65535 < 2 ^ 32).
      { rewrite land16_wrap32 by lia. pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ 16) ltac:(lia)) as Q. change (2 ^ 16) with 65536 in Q. lia. }
      assert (HW2 : WINV (mkW (iset_mode (iset_mode (iset_length s (Z.land (wrap32 (ir_hold r1)) 65535)) COPY_) COPY) c (irset_bits (irset_hold r1 0) 0))).
      { unfold WINV. cbn [w_s w_c w_r]. split.
        { destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14). unfold CORE. ired. repeat (split; [assumption|]). exact RL16. }
        split. { unfold REGS, HB. ired. change (2 ^ 0) with 1.
                 split; [exact Rn1|]. split; [exact Rh1|]. split; [exact Rnh1|]. split; [exact Rp1|]. split; [exact Rl1|]. split; [exact Rpl1|]. split; [lia|]. split; [exact Rin1|]. split; [exact Rli1| exact Rlo1]. }
        rewrite HM in HMF, HWF. unfold MF, WF in *. cbn in HMF, HWF |- *. split; [split; [exact HMF| lia]|]. split; [rewrite EOUT, B6; exact HWF| intros E; rewrite EPUT, B3; exact (HWB E)]. }
      assert (HP2 : PATG X (mkW (iset_mode (iset_mode (iset_length s (Z.land (wrap32 (ir_hold r1)) 65535)) COPY_) COPY) c (irset_bits (irset_hold r1 0) 0))).
      { eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold COPY, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep]. exact Pisr. }
      pose proof (storedA_tail_ok flush X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 EF RF N6 EQ) as W.   (* [F] *) to_cps RT AF W cf1 Hc1' Σ MST. intros cf2 Hc2.
      destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (q2 & HK2 & HH2) & Hc2'). clear Hc2.
      pose proof (copyA__pre X _ c _ Σ q2 ms2 HK2 HH2 XO HS ltac:(exact (proj1 (proj2 HW2))) ltac:(eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold COPY_, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep]; exact Pisr)) as W2.
      to_cps RT AF W2 cf2 Hc2' Σ MST. intros cf3 Hc3.
      destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms3 & (q3 & HK3 & HH3) & Hc3'). clear Hc3.
      exact (CCORE X _ c _ Σ PMc q3 ms3 FDO MST HK3 HH3 XO HS HW2 HT HP2 eq_refl EF T cf3 Hc3' Hk).
    -
      pose proof (storedA_tail_bad X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 NEQ) as W. to_cps RT AF W cf1 Hc1' Σ MST. intros cf2 Hc2.
      apply Hk. exists Σ. split; [apply za_same_refl0|]. eapply ASTA_conseq; [exact Hc2|]. intros ms2 H2. split; [exact (IPOSTJ_of_IPOST RT _ _ _ _ _ H2)|].
      cbn [wof]. eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| exact Pf0| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| | bk_keep]. exact Pisr. }
  pose proof (storedA_bb X s c r Σ x11 x12 ms0 HL XO HS HREGS) as W0. to_cps RT AF W0 cf Hcf Σ MST. intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (q1 & [(HB31 & HK1 & HQ1)|(HB32 & HK1 & HQ1)]) & Hc1'). clear Hc1.
  -
    pose proof (storedG_nb X s c (bb_r r) Σ q1 ms1 HK1 HQ1 XO HS HREGSb HPb HB31) as W. to_cps RT AF W cf1 Hc1' Σ MST. intros cf2 Hc2.
    destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & HN & Hc2'). clear Hc2.
    destruct HN as [(r1 & q2 & EN & HJ & HQ2)|(r1 & EN & HLV)].
    + apply (JOIN cf2 r1 q2 EN); [exact HQ2| eapply ASTA_conseq; [exact Hc2'| intros ms' <-; exact HJ]].
    +
      rewrite (arm_STORED_dry flush s c r _ EN) in Hk.
      apply Hk. exists Σ. split; [apply za_same_refl0|]. eapply ASTA_conseq; [exact Hc2'|]. intros ms' <-. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s (bb_r r) r1 HREGSb ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c _ r1 HPb HPL).
  -
    apply (JOIN cf1 (bb_r r) q1); [rewrite Zg_infl_defs.NB_top; apply Zg_infl_defs.NB_done; lia| exact HQ1| eapply ASTA_conseq; [exact Hc1'| intros ms' <-; exact HK1]].
Qed.
End A_STORED.
