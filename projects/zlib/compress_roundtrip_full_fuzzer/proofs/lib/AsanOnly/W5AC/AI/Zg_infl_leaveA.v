(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_leaveA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_leaveA.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 9909e2b39acf068db40fbc4f0cfaf4a0 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_lvkitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zg_adler32_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_pureA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.   (* [N6a] crc32 at
  this image, qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZChkAdl.   (* [N6a] bZ, qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.   (* [N6a]
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_linvA.   (* [N6a]
  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
(* [N6a] a W5N text or the crc32 walk in the load closure may set this zify flag to false globally; c14's proofs here
   were built with it true *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Notation lv_condv := Z_infl_leave2.lv_condv.

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac Lia.lia ::=
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                  Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                  Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ].
Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

Definition ckf (s : inflate_state) : Prop := is_flags s = 0 /\ adler_canon (is_check s).

Section LEAVE.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis ADLER32 : adler32_specA.

Lemma adler32_callL : forall (sp lo adler B : Z) (d : list byte)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (len : Z),
  stk asegs m lo sp -> lo <= sp - 160 -> 0x7fff7f800000 <= lo -> sp < 2^63 ->
  0 <= adler < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^47 -> Z.of_nat (length d) < 2^32 ->
  (B + Z.of_nat (length d) <= lo \/ sp <= B) ->
  bytes_at asegs m B d -> acc asegs m B (Z.of_nat (length d)) -> client_consts m -> mem_inv asegs m ->
  len = Z.of_nat (length d) ->
  evt asegs (adler32_postAS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (adler32_z_spec adler B d) lo m)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz adler) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ADLER32) fc None m (seg_rom asegs)).
Proof. intros. subst. apply ADLER32; assumption. Qed.

(* [N6a] the stack part reaches down to lo: the gzip leave's crc32 post munches [lo, sp) (adler32's [sp - 160, sp) is
   inside it) *)
Definition lv_W (X : ictx) : list ivl :=
  [(ix_lo X, ix_spb X); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].

Lemma lv_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (lv_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold lv_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.

Lemma leaveA_pre : forall X w Σ ms,
  ILEAVE RT X w Σ ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> LINV X w ->   (* [N6a] *)
  ir_in (w_r w) = arr_len (ic_input (w_c w)) ->
  evt asegs (ILVJ RT X (lv_w w) Σ) ms.
Proof using AF ADLER32.   (* [A14] g-residue 11-11: for -vos (              ) *)
  intros X [s c r] Σ ms HL XO HS HW HA HP EIN. unfold Z_infl_leave.lv_w. cbn [w_s w_c w_r] in *.
  pose proof (okL_WINV 0 _ HW HA) as HOK.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (LINV_leaveA X (mkW s c r) XO HW HP) as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW) & RWS0).   (* [N6a] *)
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  assert (RM : HEAD <= is_mode s <= MEM) by exact (MF_mode_range _ _ _ _ HMF). unfold HEAD, MEM in RM.
  assert (RL : 0 <= is_last s <= 1) by lia.
  assert (RIN : 0 <= ir_in r < 2^31 /\ ir_in r - ir_have r = ir_next r) by (rewrite Pin in *; lia).
  destruct RIN as [RIN EIH].
  assert (RPUT : ir_put r <= Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31) by (rewrite Pout in Rpl; lia).
  set (o := ir_out r - ir_left r) in *.
  assert (RO : 0 <= o <= ir_put r) by exact POL.

  assert (HFL : 0 < o -> Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s))   (* [N6a] *)
    by (intros EO1; destruct Pfl as [Pf|(_ & _ & _ & Pf)]; [exact Pf| exfalso; lia]).
  assert (HCK : 0 < o -> Z.land (is_wrap s) 4 <> 0 -> is_flags s = 0 -> adler_canon (is_check s)).   (* [N6a] *)
  { intros EO1 W4 Pz. apply leave_okb_ok; [| exact W4| exact Pz].
    unfold okL in HOK. cbn [w_s] in HOK.
    destruct ((is_mode s =? DICT) || (is_mode s =? MEM) || (is_mode s =? SYNC)) eqn:EM; [|apply andb_prop in HOK; exact (proj1 HOK)].
    exfalso. apply orb_prop in EM. destruct EM as [EM|EM]; [apply orb_prop in EM; destruct EM as [EM|EM]|]; apply Z.eqb_eq in EM.
    - pose proof (Z_infl_defs.NOPUTb_false _ _ PNP (or_intror (or_introl EM))). lia.
    - pose proof (Z_infl_defs.NOPUTb_false _ _ PNP (or_intror (or_intror EM))). lia.
    - rewrite EM in RM. unfold SYNC in RM. lia. }
  rewrite lv_pre_shape. cbv zeta.
  assert (EO : wrap32 (ir_out r - ic_avail_out (c_rest c r)) = o) by (cbn [c_rest ic_avail_out icset_avail_in icset_next_in icset_avail_out]; fold o; apply wrap32_id; lia).
  assert (EI : wrap32 (ir_in r - ic_avail_in (c_rest c r)) = ir_next r) by (cbn [c_rest ic_avail_in icset_avail_in]; rewrite EIN, <- Rnh; replace (ir_next r + ir_have r - ir_have r) with (ir_next r) by lia; apply wrap32_id; lia).
  rewrite EO, EI.   (* [N6a] the wrap test is split at the code's own test below *)
  clear RH Rin HCORE HMF HWB PL PHD HREGS HOK HWF.
  destruct HL as (x22 & x5 & x6 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x31 & x7 & F & fc & m & -> & HMEM & HA0).
  pose proof HMEM as ((r0 & retw & v488 & v504 & j0 & j112 & j512 & j520 & Ei & Eo & Ep & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *. rewrite Ei, Eo, Ep in FRM.
  ix_open XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (lv_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (lv_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (lv_W X) (ix_lo X) HA0); [rewrite SP0; lia| exact MU'| exact WM'| exact (lv_W_client X Σ XO HS)]. }
  unfold lv_W in MU, AM.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.

  clear XFr Pfl. assert (SPB : ix_lo X + 65648 <= ix_spb X /\ ix_spb X + 640 <= bv_unsigned (ix_sp X) /\ bv_unsigned (ix_sp X) + 16 <= 2 ^ 47 /\ ix_spb X mod 32 = 0 /\ 0x7fff7f800000 <= ix_lo X) by lia.
  clear XSt. rename SPB into XSt.
  zhide.
  unfold PC_LEAVE.

  zs. zs. zs.
  zs. zs. zs. if_false. zs.
  zs. zs. zs. if_true. zs.
  zs. zs. zs. if_false. zs. zs.
  zs. zs. zs. if_true. zs. zs.
  zs. zs. zs. if_false. zs. zs.

  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. rewrite !land_u32_small by lia. rewrite EIH. zs. zs. zs. zs.
  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. rewrite !land_u32_small by lia. fold o. zs. zs.
  zs. zs. zs. zs. if_true.
  zs. zs. zs.

  zs. zs. zs. zs. if_false.
  rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD. zs.
  destruct Pw as [W0|WR0].
  { (* [N6a] raw (wrap 0): wrap & 4 is clear, so no check update;                        , the out = 0 case's tail *)
    assert (EW4 : (Z.land (is_wrap (s_rest s r)) 4 =? 0) = true) by (change (is_wrap (s_rest s r)) with (is_wrap s); rewrite W0; reflexivity).
    assert (ZW4 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 0) by (rewrite W0; reflexivity).
    rewrite EW4. cbn [negb andb]. rewrite ?ZW4. zs. first [if_true | br_true].
    clear HCK HFL.
    apply evt_done. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVJ_intro; ired; try reflexivity; try exact (AM _ MU WM); try (f_equal; lia).
    lv_close_imeml m c. }
  assert (EW4 : (Z.land (is_wrap (s_rest s r)) 4 =? 0) = false) by (change (is_wrap (s_rest s r)) with (is_wrap s); destruct WR0 as [E|[E|E]]; rewrite E; reflexivity).
  assert (ZW4 : Z.land (bv_unsigned (zx8 (wz (is_wrap s)))) 4 = 4) by (destruct WR0 as [E|[E|E]]; rewrite E; reflexivity).
  assert (W4 : Z.land (is_wrap s) 4 <> 0) by (destruct WR0 as [E|[E|E]]; rewrite E; discriminate).
  rewrite EW4. cbn [negb andb]. rewrite ?ZW4. zs. first [if_false | br_false]. zs. zs. br_cases K.
  -
    assert (EO0 : o = 0) by lia. clear HCK HFL. rewrite EO0 in *. change (0 =? 0) with true. cbn [negb].
    apply evt_done. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVJ_intro; ired; try reflexivity; try exact (AM _ MU WM); try (f_equal; lia).
    lv_close_imeml m c.
  -
    assert (EO1 : 0 < o) by lia.
    destruct (HFL EO1) as [[Pf0|GZ]|(W0' & _)]; [ | | exfalso; destruct WR0 as [E|[E|E]]; lia].
    2:{ (* [N6a] gzip: the check update is crc32 (                 taken,                          , back at        ,          ) *)
      clear HCK.
      pose proof GZ as ((GZ1 & GZ2 & GZ3) & CKR).
      replace (o =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
      assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))) = o).
      { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      assert (EV : UPDATE_CHECK_bytes (s_rest s r) (is_check (s_rest s r)) (arr_slice (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r) - o) o)
                   = crc32_upd (is_check s)
                     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.ZChkAdl.bZ (map (Z_to_bv 8)
                     (arr_slice (ic_outbuf c) (ir_put r - o) o)))).
      { unfold UPDATE_CHECK_bytes, s_rest, c_rest. ired. replace (is_flags s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
        rewrite Zg_infl_leave.bZ_slice by (first [lia | intros i Hi; apply POB; lia]). reflexivity. }
      rewrite EV.

      zs. zs. zs. zs. if_false.
      zs. zs. zs. zs. zs. if_true.
      zs. zs. zs. zs. zs. replace (il_NO (ix_L X) + ir_put r + - o) with (il_NO (ix_L X) + (ir_put r - o)) by lia.
      zs. first [if_false | br_false]. zs. zs.

      pose proof (ix_strm_apart RT AF X Σ m XO HS HA0) as [_ SEPNO0]. pose proof (xo_os _ XO) as SEPOS. unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in SEPOS.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        cp_mid RT AF X Σ m mc MU XO HS HA0 CPA CPc;   (* n = 0: chunk or frame slot *)
        destruct (ix_out_home RT AF X Σ mc XO HS (AM mc MU WM) CPc) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq); clear CPc;
        pose proof (acc_sub asegs mc q l (il_NO (ix_L X) + (ir_put r - o)) o ACC ltac:(lia) ltac:(lia)) as ACCo; clear ACC;
        pose proof OUT as OUTc; unfold iout in OUTc;
        lazymatch type of MU with munch ?W _ _ => apply (u8arr_transport asegs W m mc) in OUTc end; [| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; clear - XSt XNo XLay SEPNO0 SEPOS; lia]
      end.
      pose proof (iout_slice_bytesA _ _ _ _ _ (ir_put r - o) o OUTc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BY. clear OUTc.
      eapply evt_cut.
      { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          apply (CrcA_wrap.crc32_specA RT AF Σ (ix_lo X) (is_check s) (il_NO (ix_L X) + (ir_put r - o)) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o)));
          [ assumption
          | exact (af_client_consts RT AF Σ mc (AM mc MU WM))
          | exact (AM mc MU WM)
          | rewrite SP0; pose proof (xo_stack _ XO); lia
          | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
          | rewrite EUB; unfold CrcA_kit.ZA_CRC32_STACK; lia
          | rewrite EUB; unfold USTACK_TOP; lia
          | lia | lia | rewrite LSL; lia | rewrite LSL; lia | left; rewrite LSL; lia
          | exact BY | rewrite LSL; exact ACCo
          | reflexivity | reflexivity | rewrite LSL; reflexivity ] end. }
      cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MUa & WMa & MI1 & STK1).
      rewrite EUB in MUa, STK1.
      rewrite (ret_pc_even 0xa3e58) by lia.
      lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m1 MUa WMa end. clear MUa WMa.
      zs.

      zs. zs. zs. zs. zs. zs. if_true.
      zs. zs.
      zs. zs. zs. zs. zs. if_true.
      zs. zs.
      apply evt_done. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVJ_intro; ired; try reflexivity; try exact (AM _ MU WM); try (f_equal; lia).
      clear Pgz W4 K.
      lv_close_imeml m c. }
    destruct (HCK EO1 W4 Pf0) as (CK1 & CK2 & CK3). clear HCK HFL.
    replace (o =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))) = o).
    { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
    assert (EV : UPDATE_CHECK_bytes (s_rest s r) (is_check (s_rest s r)) (arr_slice (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r) - o) o)
                 = adler32_z_spec (is_check s) (il_NO (ix_L X) + (ir_put r - o)) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o))).
    { unfold UPDATE_CHECK_bytes, s_rest, c_rest. ired. rewrite Pf0. cbn [Z.eqb negb]. unfold iadler32_upd.
      rewrite (Zg_infl_pure.adler32_z_spec_any (is_check s) _ _ (conj CK1 (conj CK2 CK3))) by lia.
      rewrite Zg_infl_leave.bZ_slice by (first [lia | intros i Hi; apply POB; lia]). reflexivity. }
    rewrite EV. rewrite Pf0 in GA.

    zs. zs. zs. zs. if_false.
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. replace (il_NO (ix_L X) + ir_put r + - o) with (il_NO (ix_L X) + (ir_put r - o)) by lia.
    zs. br_true. zs. zs.

    pose proof (ix_strm_apart RT AF X Σ m XO HS HA0) as [_ SEPNO0]. pose proof (xo_os _ XO) as SEPOS. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in SEPOS.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      cp_mid RT AF X Σ m mc MU XO HS HA0 CPA CPc;   (* n = 0: chunk or frame slot *)
        destruct (ix_out_home RT AF X Σ mc XO HS (AM mc MU WM) CPc) as (q & l & Hq1 & Hq2 & _ & ACC & _ & _ & INq); clear CPc;
      pose proof (acc_sub asegs mc q l (il_NO (ix_L X) + (ir_put r - o)) o ACC ltac:(lia) ltac:(lia)) as ACCo; clear ACC;
      pose proof OUT as OUTc; unfold iout in OUTc;
      lazymatch type of MU with munch ?W _ _ => apply (u8arr_transport asegs W m mc) in OUTc end; [| exact MU| exact WM| rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; clear - XSt XNo XLay SEPNO0 SEPOS; lia]
    end.
    pose proof (iout_slice_bytesA _ _ _ _ _ (ir_put r - o) o OUTc ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as BY. clear OUTc.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (adler32_callL (ix_spb X) (ix_lo X) (is_check s) (il_NO (ix_L X) + (ir_put r - o)) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) (ir_put r - o) o)));
        [ first [exact STK| eapply stk_wmono'; [exact STK| exact WM]] | lia| lia| lia| lia| lia| rewrite LSL; lia| rewrite LSL; lia| rewrite LSL; lia
        | exact BY | rewrite LSL; exact ACCo
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))| assumption| rewrite LSL; reflexivity] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m1 & -> & MUa & WMa & MI1 & STK1).
    unfold ZA_ADLER32_RA. rewrite (ret_pc_even 0xa3e64) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m1 MUa WMa end. clear MUa WMa.

    zs. zs. zs. zs. zs. zs. if_true.
    zs. zs.
    zs. zs. zs. zs. zs. if_true.
    zs. zs.
    apply evt_done. unfold s_rest, c_rest. cbn [fst snd]. eapply ILVJ_intro; ired; try reflexivity; try exact (AM _ MU WM); try (f_equal; lia).
    clear Pgz W4 K.
    lv_close_imeml m c.
Qed.

End LEAVE.
