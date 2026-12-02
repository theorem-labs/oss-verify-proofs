(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_lenextA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                             md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                           md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_lenextA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_lenextA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_lenextA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 8f9bdcaaa6366768850433b73269e99d *)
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_a_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DISTEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_a_lenextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.R_cache_defs_x.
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
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.

Definition PC_LENEXT_NB : Z := 0xa1350.
Definition PC_LENEXT_OFF : Z := 0xa4918.
Definition PC_LENEXT_P : Z := 0xa13b8.
Definition PC_LENEXT_J : Z := 0xa2e2c.
Definition PC_LENEXT_W : Z := 0xa4920.

Section A_LENEXT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition LXE (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  hhome X r q /\ h13 q = wz (is_extra s).
Definition LXO (X : ictx) (r : iregs) (q : iscrh) : Prop := hhome X r q.

Definition LXQ (X : ictx) (s : inflate_state) (r : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  h14 q = wz (il_NI (ix_L X) + ir_next r1) /\ h12 q = wz (ir_have r1) /\ h15 q = wz (ir_bits r1) /\ h23 q = wz (ir_hold r1)
  /\ h13 q = wz (is_extra s) /\ h1 q = wz (ix_Fr X).

Definition LXW (X : ictx) (r0 rt : iregs) (q : iscrh) : Prop :=
  h14 q = wz (il_NI (ix_L X) + ir_next rt) /\ h12 q = wz (ir_have rt) /\ h5 q = wz (ir_bits rt) /\ h23 q = wz (ir_hold rt)
  /\ h15 q = wz (il_As (ix_L X) + 8) /\ h1 q = wz (ix_Fr X).

Definition PC_LENEXT_L : Z := 0xa1384.

Definition LXL (X : ictx) (s : inflate_state) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h13 q = wz (is_extra s) /\ h17 q = wz (is_extra s)
  /\ h7 q = wz (ir_have r0) /\ h28 q = wz (ir_bits r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h5 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h15 q = wz (ir_bits r) /\ h16 q = wz (ir_bits r) /\ h12 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

Lemma lenextG_loop : forall f X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_LENEXT_L q ms -> LXL X s r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  PATG X (mkW s c r) -> 1 <= is_extra s <= 15 ->
  ir_bits r < is_extra s -> is_extra s <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS_k f (is_extra s) (mkW s c r)) PC_LENEXT_J (LXQ X s r0)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 HP REX HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  apply (id : _ -> hide _) in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold LXL in HQ. hred_in HQ.
  destruct HQ as (E1 & E13 & E17 & E7 & E28 & E11 & E5 & E15 & E16 & E12 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LENEXT_L.
  zs. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f (is_extra s) s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs.
      zs. zs. zs. zs. zs. zs. if_true.
      rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_zx32 (ir_have r0)) by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
      rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) in FRM by lia. rewrite ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.shl32_shr32 (ir_have r0)) in FRM by lia.
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|].
      rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
      replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)]. ma_close_imeml RT AF m c. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  pose proof (Zg_infl_defs.pulled_eqs r0 (pullr c r) HPL01) as (Qp1 & Ql1 & Qi1 & Qo1 & Qr1).
  apply (id : _ -> hide _) in RH.
  zs. zs. zs. br_true. zs. zs. br_true.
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
      assert (REST : forall y10 y14 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LENEXT_P) fc rv mm ro)) end).
  { intros y10 y14. unfold PC_LENEXT_P. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite ?swrap32_small by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f (is_extra s) s c r) by lia. unfold hide in RH.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold LXL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact (PATG_pulledA X s c r (pullr c r) HP HPL1) | exact REX
                 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f (is_extra s) s c r) by lia. rewrite (Zg_infl_defs.NB_done f (is_extra s) s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [| exact HA].
         eapply IMEMK_regs; [apply IMEMK_of_IMEM; exact HMEM| exact Qi1| exact Qo1| exact Qr1| exact Qp1| exact Ql1].
      -- unfold hide in RH. unfold LXQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma lenextG_nb : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENEXT_NB q ms -> LXE X s r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> 1 <= is_extra s <= 15 ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS (is_extra s) (mkW s c r)) PC_LENEXT_J (LXQ X s r)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HE XO HS HREGS HP REX.
  destruct HL as (m & -> & HMEM & HA).
  unfold LXE, hhome in HE. hred_in HE. destruct HE as ((E1 & E15 & E5 & E17 & E23) & E13). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & _).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_LENEXT_NB. rewrite Zg_infl_defs.NB_top.
  zs. br_cases K.
  2:{
      rewrite (Zg_infl_defs.NB_done 8 (is_extra s) s c r) by lia.
      zs. zs. zs. zs.
      apply evt_done. left. eexists r, _. split; [reflexivity| split].
      + eapply ILOOPk_intro; try reflexivity; [apply IMEMK_of_IMEM; exact HMEM| exact HA].
      + unfold LXQ. hred. repeat split; reflexivity. }
  zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. rewrite ?land_u32_small by lia. unfold hide in RH.
  eapply (lenextG_loop 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold LXL; hred; repeat split; reflexivity
    | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact HP | exact REX | lia
    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Lemma lenextA_was : forall X s1 c r0 rt Σ q ms,
  ILOOPk RT X (mkW s1 c r0) Σ PC_LENEXT_W q ms -> LXW X r0 rt q -> ix_ok X -> IΣ RT X Σ -> (is_window_blk s1 <> None -> ix_hasw X = true) ->
  (is_window_blk s1 <> None -> is_wbits s1 = ix_wb X) ->   (* [N4a]         P4: r9b's Pwbw *)
  ir_in rt = ir_in r0 -> ir_out rt = ir_out r0 -> ir_ret rt = ir_ret r0 -> ir_put rt = ir_put r0 -> ir_left rt = ir_left r0 -> 0 <= ir_next rt ->
  0 <= is_length s1 < 2^31 -> 0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (lx_fin s1) c rt) Σ PC_DIST q' ms' /\ hhome X rt q') ms.
Proof.
  intros X s1 c r0 rt Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS Pwin Pwbw EI EO ER EP EL RN RLEN RPUT.
  unfold LXW in HQ. hred_in HQ. destruct HQ as (E14 & E12 & E5 & E23 & E15 & E1).
  subst x14 x12 x5 x23 x15 x1.
  iarm_openk HL. hred.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LENEXT_W.

  zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.

  zs. zs. zs. if_true. zs. zs. zs. clear XOS XSEP. zs. zs.
  unfold hide in Pwin.
  apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold hhome; hred; repeat split; ireg. }
  unfold lx_fin, iset_mode, iset_was. ired. rewrite <- EI, <- EO, <- ER, <- EL in FRM. rewrite <- EP in FRM, OUT, LOB. ma_close_imem RT AF m c.
Qed.

Lemma lenextA_fin : forall X s c r r1 Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LENEXT_J q ms -> LXQ X s r r1 q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  ir_in r1 = ir_in r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_put r1 = ir_put r -> ir_left r1 = ir_left r ->
  1 <= is_extra s <= 15 -> 1 <= is_length s < 2^16 -> is_extra s <= ir_bits r1 <= 63 -> 0 <= ir_hold r1 < 2^64 ->
  0 <= ir_have r1 < 2^32 -> 0 <= ir_next r1 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (lx_fin (lx_s s (ir_hold r1))) c (ddrop r1 (is_extra s))) Σ PC_DIST q' ms'
                        /\ hhome X (ddrop r1 (is_extra s)) q') ms.
Proof.
  intros X s c r r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP
         EI EO ER EP EL REX RLEN RB1 RH1 RHV1 RN1 RPUT.
  unfold LXQ in HQ. hred_in HQ. destruct HQ as (E14 & E12 & E15 & E23 & E13 & E1).
  subst x14 x12 x15 x23 x13 x1.
  iarm_openk HL. hred.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (bv_swrap32_range (is_back s)) as RBK. pose proof (sx32_wz_u (is_back s)) as EBK. set (bk := bv_swrap 32 (is_back s)) in *.
  zhide. unfold PC_LENEXT_J.

  zs. zs. br_true.
  zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs. rewrite clang_mask32 by lia.
  assert (RO : 0 <= Z.ones (is_extra s) < 18446744073709551616).
  { rewrite Z.ones_equiv. pose proof (Z.pow_le_mono_r 2 (is_extra s) 15 ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 2 (is_extra s) ltac:(lia) ltac:(lia)). lia. }
  zs.
  pose proof (land_ones_rng (ir_hold r1) (is_extra s) ltac:(lia)) as RV. set (v := Z.land (ir_hold r1) (Z.ones (is_extra s))) in *.
  assert (RV' : 0 <= v < 32768) by (split; [lia|]; eapply Z.lt_le_trans; [exact (proj2 RV)|]; change 32768 with (2^15); apply Z.pow_le_mono_r; lia).
  clear RV.
  assert (EV : BITSv (ir_hold r1) (is_extra s) = v) by (unfold v; apply BITSv_land; lia).
  zs. zs. zs.

  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs.
  zs. zs. zs. if_true. zs. rewrite ?EBK. zs. zs. rewrite (land63_small (is_extra s)) by lia. zs. zs. clear XOS XSEP.
  zs. zs.
  eapply (evt_cut bsegs (fun ms' => exists q', ILOOPk RT X (mkW (lx_s s (ir_hold r1)) c r) Σ PC_LENEXT_W q' ms' /\ LXW X r (ddrop r1 (is_extra s)) q')).
  { unfold hide in Pwin.
    apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold LXW, ddrop. hred. ired. repeat split; try reflexivity; ireg. }
    unfold lx_s, iset_back, iset_length. ired. rewrite EV, (wrap32_id (is_length s + v)) by lia. ma_close_imemk RT AF m c.
    all: first [apply le4_swrap32_r | unfold bk; apply le4_back_add]. }
  intros ms1 (q' & H1 & HQ1).
  pose proof (Z_infl_a_dist.ddrop_facts' r1 (is_extra s) ltac:(lia) ltac:(lia) RH1) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  refine (lenextA_was X (lx_s s (ir_hold r1)) c r (ddrop r1 (is_extra s)) Σ q' ms1 H1 HQ1 XO HS _ _ _ _ _ _ _ _ _ RPUT); try congruence.
  all: first [ unfold lx_s, iset_back, iset_length; ired; exact Pwin
             | intros _; unfold lx_s, iset_back, iset_length; ired; first [assumption | match goal with H : is_wbits _ = _ |- _ => exact H end]
             | unfold ddrop; ired; lia
             | unfold lx_s, iset_back, iset_length; ired; rewrite EV, (wrap32_id (is_length s + v)) by lia; lia ].
Qed.

Lemma lenextA_off : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENEXT_OFF q ms -> LXO X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  1 <= is_length s < 2^16 -> 0 <= ir_next r -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPh RT X (mkW (lx_fin s) c r) Σ PC_DIST q' ms' /\ hhome X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HE XO HS HP RLEN RN RPUT.
  destruct HL as (m & -> & HMEM & HA).
  unfold LXO, hhome in HE. hred_in HE. destruct HE as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  unfold PC_LENEXT_OFF. zs. zs.
  eapply (evt_cut bsegs (fun ms1 => exists q', ILOOPk RT X (mkW s c r) Σ PC_LENEXT_W q' ms1 /\ LXW X r r q')).
  { apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [apply IMEMK_of_IMEM; exact HMEM| exact HA]| unfold LXW; hred; repeat split; reflexivity]. }
  intros ms1 (q' & H1 & HQ1). exact (lenextA_was X s c r r Σ q' ms1 H1 HQ1 XO HS Pwin ltac:(intros _; first [assumption | match goal with H : is_wbits _ = _ |- _ => exact H end]) eq_refl eq_refl eq_refl eq_refl eq_refl RN ltac:(lia) RPUT).
Qed.

Section LenExt.
Hypothesis DIST_CORE : dist_coreG RT.

Definition lenext_core_onG : Prop := forall X w Σ q ms,
  ILOOPh RT X w Σ PC_LENEXT_NB q ms -> LXE X (w_s w) (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) <> 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.
Definition lenext_core_offG : Prop := forall X w Σ q ms,
  ILOOPh RT X w Σ PC_LENEXT_OFF q ms -> LXO X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = LENEXT -> is_extra (w_s w) = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (arm_LENEXT ivar_ref w) ms' /\ PATG X (wof (arm_LENEXT ivar_ref w))) ms.

Lemma lenextG_core_on : lenext_core_onG.
Proof.
  intros X [s c r] Σ q ms HL HE XO HS HW HT HP HM NE0. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & REX & RLEN).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))).
  { exact (put_rangeG X (mkW s c r) HW HP). }
  rewrite (arm_LENEXT_on s c r NE0).
  eapply evt_cut; [exact (lenextG_nb X s c r Σ q ms HL HE XO HS HREGS HP ltac:(lia))|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c (is_extra s) s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). eapply PATG_pulledA; [exact HP| exact HPL]. }
  rewrite EN.
  assert (HN : lenext_next (mkW s c r) = Some (mkW (lx_fin (lx_s s (ir_hold r1))) c (ddrop r1 (is_extra s)))).
  { unfold lenext_next. cbn [w_s w_c w_r]. replace (is_extra s =? 0) with false by (symmetry; apply Z.eqb_neq; exact NE0). rewrite EN. reflexivity. }
  destruct (lenext_next_WINV _ _ HW HM HN) as [HW2 HM2].
  destruct (Zg_infl_defs.NBG_run_facts c (is_extra s) s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HBX & _).
  destruct (Zg_infl_defs.nbG_r1_facts c r r1 (is_extra s) HREGS1 HPL HBX) as (EI & EO & ER & EP & EL & RB1 & RH1 & RHV1 & RN1).
  assert (HT2 : ATY (lx_fin (lx_s s (ir_hold r1)))) by (apply (ATY_same s); [exact HT| reflexivity..]).
  assert (HP2 : PATG X (mkW (lx_fin (lx_s s (ir_hold r1))) c (ddrop r1 (is_extra s)))).
  { eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold lx_fin; cbn [is_mode iset_mode]; unfold DIST, FLAGS, HCRC; lia| reflexivity| reflexivity| reflexivity| exact EP| reflexivity| exact EO| exact EL| reflexivity| exact Pisr|].

    unfold bk_ok, lx_fin, lx_s. rewrite HM. cbn -[Z.add Z.mul Z.opp Z.sub Z.le Z.lt Z.eqb swrap32]. unfold bkmax. cbn -[swrap32 Z.le Z.add]. intros [B1 B2].
    rewrite swrap32_id by lia. lia. }
  eapply evt_cut.
  { destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
    exact (lenextA_fin X s c r r1 Σ q1 ms1 (ILOOPk_regs RT X s c r1 r Σ _ q1 ms1 HJ (eq_sym EI) (eq_sym EO) (eq_sym ER) (eq_sym EP) (eq_sym EL)) HQ XO HS HP EI EO ER EP EL ltac:(lia) RLEN RB1 RH1 RHV1 RN1 ltac:(lia)). }
  intros ms2 (q2 & H2 & HH2). cbv beta in H2.
  exact (DIST_CORE X _ Σ q2 ms2 H2 HH2 XO HS HW2 HT2 HP2 HM2).
Qed.

Lemma lenextG_core_off : lenext_core_offG.
Proof.
  intros X [s c r] Σ q ms HL HE XO HS HW HT HP HM E0. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & REX & RLEN).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))).
  { exact (put_rangeG X (mkW s c r) HW HP). }
  assert (RN : 0 <= ir_next r) by (destruct HREGS as (Rn & _); lia).
  rewrite (arm_LENEXT_off s c r E0).
  assert (HN : lenext_next (mkW s c r) = Some (mkW (lx_fin s) c r)).
  { unfold lenext_next. cbn [w_s w_c w_r]. rewrite E0. reflexivity. }
  destruct (lenext_next_WINV _ _ HW HM HN) as [HW2 HM2].
  assert (HP2 : PATG X (mkW (lx_fin s) c r)).
  { eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| exact Pf0| unfold lx_fin; cbn [is_mode iset_mode]; unfold DIST, FLAGS, HCRC; lia| reflexivity..| exact Pisr|].
    unfold bk_ok, lx_fin. rewrite HM. cbn -[Z.add Z.mul Z.opp Z.sub Z.le Z.lt Z.eqb swrap32]. unfold bkmax. cbn -[swrap32 Z.le Z.add]. intros [B1 B2]. lia. }
  eapply evt_cut.
  { exact (lenextA_off X s c r Σ q ms HL HE XO HS HP RLEN RN RPUT). }
  assert (HT2 : ATY (lx_fin s)) by (apply (ATY_same s); [exact HT| reflexivity..]).
  intros ms2 (q2 & H2 & HH2). exact (DIST_CORE X _ Σ q2 ms2 H2 HH2 XO HS HW2 HT2 HP2 HM2).
Qed.

Lemma arm_LENEXT_okG : forall flush, arm_stmtg RT flush LENEXT PC_LENEXT (arm_LENEXT ivar_ref).
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM, HT.
  pose proof HW as (_ & _ & HMF & _). cbn [w_s w_c w_r] in HMF. rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & _ & REX & _).
  iarm_open HL. ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof ST as [GA _ _ _ _ _ _ _]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (HM0 : IMEM X (mkW s c r) m).
  { apply IMEM_intro; [exists j0, j8, j16, j232, j320, j544, j552; unfold iframe_cells, islots; cbv zeta; exact FRM| exact SAV| exact FAK| exact STK
                      | exact ZS| exact ST| exact ZSH| exact IN| exact OUT| exact MI| exact CPA| exact WM0]. }
  unfold PC_LENEXT. zs. zs. zs. zs. zs. if_true. zs.
  destruct (Z.eq_dec (is_extra s) 0) as [E0|NE0].
  - rewrite E0. zs. br_false. zs.
    eapply (evt_cut bsegs (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_LENEXT_OFF q' ms1 /\ LXO X r q')).
    { apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [exact HM0| exact HA]| unfold LXO, hhome; hred; repeat split; reflexivity]. }
    intros ms1 (q' & H1 & HE). exact (lenextG_core_off X (mkW s c r) Σ q' ms1 H1 HE XO HS HW HT HP HM E0).
  - zs. br_true.
    eapply (evt_cut bsegs (fun ms1 => exists q', ILOOPh RT X (mkW s c r) Σ PC_LENEXT_NB q' ms1 /\ LXE X s r q')).
    { apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [exact HM0| exact HA]| unfold LXE, hhome; hred; repeat split; reflexivity]. }
    intros ms1 (q' & H1 & HE). exact (lenextG_core_on X (mkW s c r) Σ q' ms1 H1 HE XO HS HW HT HP HM NE0).
Qed.
End LenExt.
End A_LENEXT.
