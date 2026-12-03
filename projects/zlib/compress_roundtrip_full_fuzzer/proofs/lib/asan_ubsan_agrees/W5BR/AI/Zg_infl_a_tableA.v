(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_tableA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_tableA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_tableA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_tableA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb abafe0aa131154e62ee8713988f48d82 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TABLE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK3.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_tableA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_matchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_distextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_dist1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_distA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenextA.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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

Definition PC_TABLE_L : Z := 0xa1a1c.

Section A_TABLE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition TBL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h5 q = wz (ir_bits r0) /\ h10 q = wz (ir_have r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h14 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h12 q = wz (ir_bits r) /\ h15 q = wz (ir_bits r) /\ h20 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

Lemma tableG_loop : forall f X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_TABLE_L q ms -> TBL X r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  PATG X (mkW s c r) ->
  ir_bits r < 14 -> 14 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS_k f 14 (mkW s c r)) PC_TABLE_J (fun r1 q' => TBQ X r1 q')) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 HP HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  destruct HL as (m & -> & HMEM & HA). unfold TBL in HQ. hred_in HQ.
  destruct HQ as (E1 & E5 & E10 & E11 & E14 & E12 & E15 & E19 & E23). subst. hred.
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
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.

  pose proof (munch_refl [(ix_spb X, ix_spb X + 568)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (WCF : wclient [(ix_spb X, ix_spb X + 568)] (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X))
    by (intros lo hi x [E|[]] Hx; exact (wclient_Wf RT X Σ XO HS lo hi x (or_introl E) Hx)).
  assert (AM : forall m', munch [(ix_spb X, ix_spb X + 568)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ix_spb X, ix_spb X + 568)] (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact WCF]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_TABLE_L.
  zs. br_cases K.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f 14 s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs.
      zs. zs. zs. zs. zs. zs. zs.
      zs. if_true.
      rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_zx32 (ir_have r0)) by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
      apply evt_done. right. exists r. split; [reflexivity|].
      unfold hide in RH.

      rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
      replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)]. ma_close_imeml RT AF m c. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  pose proof (Zg_infl_defs.pulled_eqs r0 (pullr c r) HPL01) as (Qp1 & Ql1 & Qi1 & Qo1 & Qr1).
  apply (id : _ -> hide _) in RH.
  zs. zs. zs. zs. br_true.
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
      assert (REST : forall y15 y17 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 x16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_TABLE_P) fc rv mm ro)) end).
  { intros y15 y17. unfold PC_TABLE_P. pose proof IN as INu. unfold iin in INu.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) INu (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD. clear INu.
    zs. zs. clear RD. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 14 s c r) by lia. unfold hide in RH.
      eapply IH; [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold TBL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0 | exact (PATG_pulledA X s c r (pullr c r) HP HPL1)
                 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 14 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 14 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [| exact HA].
         eapply IMEMK_regs; [apply IMEMK_of_IMEM; exact HMEM| exact Qi1| exact Qo1| exact Qr1| exact Qp1| exact Ql1].
      -- unfold hide in RH. unfold TBQ. hred. rewrite E1, E2, E5, E6. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma tableG_nb14 : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_TABLE q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> ir_bits r < 14 ->
  evt bsegs (NBGk RT X Σ s c (NEEDBITS 14 (mkW s c r)) PC_TABLE_J (fun r1 q' => TBQ X r1 q')) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HREGS HP MFB.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & _).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_TABLE.
  zs. zs. br_cases K0; [exfalso; lia|].

  zs. zs. zs. zs. zs. zs.
  rewrite Zg_infl_defs.NB_top. unfold hide in RH.
  eapply (tableG_loop 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold TBL; hred; repeat split; reflexivity
    | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact HP | exact MFB
    | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Lemma tableG_fin : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TABLE_J q ms -> TBQ X r q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> 14 <= ir_bits r <= 63 -> 0 <= ir_hold r < 2^64 -> 0 <= ir_have r < 2^32 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' =>
     if (286 <? is_nlen (tb_s s (ir_hold r))) || (30 <? is_ndist (tb_s s (ir_hold r)))
     then exists x10 x11 x12 x26 x29, ILOOP RT X (mkW (iset_mode (tb_s s (ir_hold r)) BAD) (icset_msg c MSG_too_many_length_or_distance_symbols) (tb_r r)) Σ PC_DISPATCH x10 x11 x12 x26 x29 ms'
     else exists q', ILOOPk RT X (mkW (tb_s2 s (ir_hold r)) c (tb_r r)) Σ PC_LL_J q' ms' /\ LLE X (tb_s2 s (ir_hold r)) (tb_r r) q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RB RH RHV RPUT.
  unfold TBQ in HQ. hred_in HQ. destruct HQ as (E1 & E20 & E19 & E12 & E23). subst.
  iarm_openk HL. hred.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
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
  destruct (tb_ranges (ir_hold r)) as (Ra & Rb & Rc).
  assert (RBW : - 2^31 <= ir_bits r - 14 < 2^31) by lia.
  zhide. unfold PC_TABLE_J.

  zs. zs. zs. zs. zs. if_true. zs. rewrite tb_f1. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.

  zs. zs. zs. zs. zs. zs. zs. if_true. zs. zs. rewrite (tb_f2 (ir_hold r)) by lia. zs. zs.

  zs. zs. zs. zs. zs. if_true. zs. zs. zs. rewrite (tb_f3 (ir_hold r)) by lia. zs. zs. clear XOS XSEP.
  set (fa := ir_hold r mod 2^5) in *. set (fb := ir_hold r mod 2^10 / 2^5) in *. set (fz := ir_hold r mod 2^14 / 2^10) in *.
  unfold tb_s2, tb_s, tb_r. cbn [is_nlen is_ndist is_ncode is_have iset_ncode iset_ndist iset_nlen iset_have iset_mode]. fold fa. fold fb. fold fz.

  zs. zs. zs. br_cases K1.
  {
    replace (286 <? fa + 257) with true by (symmetry; apply Z.ltb_lt; lia). cbn [orb].
    zs. zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs.
    apply evt_done. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold iset_ncode; ired. unfold iset_ndist; ired. unfold iset_nlen; ired. unfold irset_bits; ired. unfold irset_hold; ired.
    ma_close_imem RT AF m c. }
  replace (286 <? fa + 257) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].

  zs. zs. br_cases K2.
  {
    replace (30 <? fb + 1) with true by (symmetry; apply Z.ltb_lt; lia).
    zs. zs. zs. zs. zs. zs. if_true. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
    zs. zs. zs.
    apply evt_done. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold iset_ncode; ired. unfold iset_ndist; ired. unfold iset_nlen; ired. unfold irset_bits; ired. unfold irset_hold; ired.
    ma_close_imem RT AF m c. }
  replace (30 <? fb + 1) with false by (symmetry; apply Z.ltb_ge; lia).

  zs. zs. zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
  zs. zs. zs. if_true. zs. zs. zs. zs. clear XOS XSEP. zs.
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold LLE. hred. ired. repeat split; ireg. }
  unfold iset_mode; ired. unfold iset_have; ired. unfold iset_ncode; ired. unfold iset_ndist; ired. unfold iset_nlen; ired. unfold irset_bits; ired. unfold irset_hold; ired.
  ma_close_imemk RT AF m c.
Qed.

Section Table.
Variable flush : Z.
Hypothesis LLCORE : lenlens_coreG RT flush.

Definition TPOSTG (X : ictx) (Σ : rts RT) (w : iw) : machine_state -> Prop := fun ms' =>
  (IPOST RT X Σ (arm_TABLE ivar_ref flush w) ms' /\ PATG X (wof (arm_TABLE ivar_ref flush w)))
  \/ (exists w2 q', arm_TABLE ivar_ref flush w = arm_LENLENS ivar_ref flush w2 /\ ILOOPk RT X w2 Σ PC_LL_J q' ms'
        /\ LLE X (w_s w2) (w_r w2) q'
        /\ WINV w2 /\ ATY (w_s w2) /\ PATG X w2 /\ is_mode (w_s w2) = LENLENS).

Lemma tableG_front : forall X w Σ q ms,
  ILOOPh RT X w Σ PC_TABLE q ms -> hhome X (w_r w) q ->
  ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = TABLE ->
  evt bsegs (TPOSTG X Σ w) ms.
Proof.
  intros X [s c r] Σ q ms HL HH XO HS HW HA HP HM. cbn [w_s w_c w_r] in *. unfold TPOSTG.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & MFB).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  eapply evt_cut; [exact (tableG_nb14 X s c r Σ q ms HL HH XO HS HREGS HP MFB)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_TABLE_leave flush _ _ EN). apply evt_done. left. split; [exact HLV|]. cbn [wof].
      destruct (Zg_infl_defs.NBG_leave_facts c 14 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  destruct (Zg_infl_defs.NBG_run_facts c 14 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB14 & _).
  destruct (Zg_infl_defs.nbG_r1_facts c r r1 14 HREGS1 HPL HB14) as (EI & EO & ER & EP & EL & RB1 & RH1 & RHV1 & RN1).
  rewrite (arm_TABLE_eq flush s c r s c r1 EN ltac:(lia) ltac:(lia)).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  eapply evt_cut.
  { destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _).
    exact (tableG_fin X s c r1 Σ q1 ms1 HJ HQ1 XO HS HP1 ltac:(lia) RH1 RHV1 ltac:(rewrite EP; lia)). }
  intros ms2 H2. unfold tb_res. cbv zeta.
  assert (HN : table_next (mkW s c r) = if (286 <? is_nlen (tb_s s (ir_hold r1))) || (30 <? is_ndist (tb_s s (ir_hold r1))) then None
                                        else Some (mkW (tb_s2 s (ir_hold r1)) c (tb_r r1))).
  { unfold table_next. rewrite EN. reflexivity. }
  destruct ((286 <? is_nlen (tb_s s (ir_hold r1))) || (30 <? is_ndist (tb_s s (ir_hold r1)))).
  - apply evt_done. left. split; [exact H2|]. cbn [wof].
    eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold BAD, FLAGS, HCRC; cbn; lia| reflexivity..| exact Pisr| bk_keep].
  - destruct H2 as (q2 & H2 & HE2). destruct (table_next_WINV _ _ HW HM HN) as [HW2 HM2].
    pose proof (table_next_ATY (mkW s c r) _ HA HN) as HA2.
    apply evt_done. right. exists (mkW (tb_s2 s (ir_hold r1)) c (tb_r r1)), q2. split; [reflexivity|]. split; [exact H2|]. split; [exact HE2|].
    split; [exact HW2|]. split; [exact HA2|]. split; [| exact HM2].
    eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold tb_s2; cbn [is_mode iset_mode]; unfold LENLENS, FLAGS, HCRC; lia| reflexivity..| exact Pisr| bk_keep].
Qed.

Lemma arm_TABLE_okG : arm_cpsg RT flush TABLE PC_TABLE (arm_TABLE ivar_ref flush) 0.
Proof.
  intros X w Σ PMc x11 x12 ms FDO MST EF HL XO HS HW HT HP HM CR T cf Hcf Hk.
  destruct (ILOOPh_of_ILOOP RT X w Σ _ _ _ _ _ _ ms HL) as (q & HK & _ & _ & _ & _ & _ & HH).
  pose proof (tableG_front X w Σ q ms HK HH XO HS HW HT HP HM) as W.
  apply (cps_realizes bsegs _ _ T cf (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : ms = ms0) => eq_ind _ (evt bsegs _) W ms0 E)) Hcf).
  intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & HT1 & Hc1'). clear Hc1.
  destruct HT1 as [[HPOST HPAT] | (w2 & q' & EQ & HL2 & HE2 & HW2 & HA2 & HP2 & HM2)].
  - apply Hk. exists Σ. split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|].
    apply (ASTA_conseq RT Σ _ _ _ cf1 Hc1'). intros ms' <-. split; [exact HPOST| exact HPAT].
  - rewrite EQ in Hk. exact (LLCORE X w2 Σ PMc q' ms1 FDO MST EF HL2 HE2 XO HS HW2 HA2 HP2 HM2 CR T cf1 Hc1' Hk).
Qed.
End Table.
End A_TABLE.
