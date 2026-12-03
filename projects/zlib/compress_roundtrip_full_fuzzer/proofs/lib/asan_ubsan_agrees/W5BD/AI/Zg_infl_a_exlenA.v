(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_exlenA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(*                         (          s1, route (S)+(Z); unit-d's list row 7): W5BD/AI/Zg_infl_a_exlenA, EXLEN at B, second half. Plan: A's live W5AD/AI/Zg_infl_a_exlenA (        ). DEV. *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_kit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_lvkitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsLA.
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
Import Z_infl_c_pure.
Local Notation pullr := RefInflateArmLib.pullr.

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_hdrkitB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_hbufA.   (* unit-d's kit r3: hb_prep / hb_crcA / wclient_hb / hk_closeB *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_crc32_ifaceB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_exlen0A.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_extraA.   (* unit-d's row 6 (ex6 0e087b22): EXCORE *)

(** * EXLEN at B, second half (row 7; plan                                       ): the tail, the FEXTRA-off skip, OS's two
    entries (ELSK = elB_skip0 at        , ELON = elB_on0 at        , the statements OS's osA names), the core and the
    arm.  FINAL edition (unit-d's        header-package ask): EXTRA's entry         (row 6) is unit-d's
    Zg_infl_a_extraA.exB_coreE, so EXCORE is a Lemma closed by `exact` and only RT / AF stay Section binders. *)

Definition PC_EL_SK : Z := 0xa1918.
Definition PC_EL_T : Z := 0xa2be0.

(** A's W5AD/AI exlenA le4_wrap32A at B: the length store (sw s8) writes the hold's low word *)
Lemma le4_wrap32B : forall z, le4 (wz z) = le4 (wz (wrap32 z)).
Proof.
  intros z. apply le4_wz_mod. rewrite Z_to_bv_unsigned, wrap32_mod.
  unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

(** EXTRA's entry state at         (the dispatcher's arm entry and both EXLEN exits): B's hhome plus t4 *)
Definition EXE (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  hhome X r q /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3).

(** at the tail's common point         (the exact frame): ra Fr, t4, a5 &mode, a2 the flags, s7 the have, s8 the hold *)
Definition ELT (X : ictx) (v12 : word) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) /\ h15 q = wz (il_As (ix_L X) + 8) /\ h12 q = v12
  /\ h25 q = wz (ir_have r1) /\ h23 q = wz (ir_hold r1).

Section B_EL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** EXTRA's core (row 6): unit-d's W5BD/AI/Zg_infl_a_extraA.exB_coreE, by exact *)
Lemma EXCORE : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_EXTRA q ms -> EXE X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXTRA -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW s c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW s c r)))) ms.
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_extraA.exB_coreE RT AF). Qed.

(** FEXTRA off, past the flags test (       ; OS's tail joins here): the head pointer's shadow, state->head is NULL
    (beqz ->        ), a7 := s7,          : mode := EXTRA (16209 - 24 via a5), into EXTRA's entry         *)
Lemma elB_skip0 : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_EL_SK q ms -> ELE X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> Zg_infl_defs.GZF (is_flags s) ->
  0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW (iset_mode s EXTRA) c r)) ms' /\ LINV X (wof (arm_EXTRA (mkW (iset_mode s EXTRA) c r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HE XO HS HREGS HP HM GZF HLEN.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  clear Pw P4 P5 PFB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  destruct HL as (m & -> & HMEM & HA). unfold ELE in HE. hred_in HE.
  destruct HE as (E1 & E29 & E15 & E5 & E25 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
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
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_EL_SK.
  zrun_to 0xa1930. zstep. rewrite Phd. if_true.
  zrun_to 0xa3210.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zstep. clear XOS XSEP.
  eapply (EXCORE X (iset_mode s EXTRA) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  + eapply ILOOPh_intro; ired; try reflexivity; [ma_close_imem RT AF m c| exact (AM _ MU WM)].
  + unfold EXE, hhome; hred; repeat split; ireg.
  + exact XO0.
  + exact HS.
  + exact HREGS0.
  + split; [| exact (bk_ok_mode_hdr s EXTRA HBK ltac:(rewrite HM; reflexivity) eq_refl)]. unfold hide in Pisr.
    eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
      | right; right; exact GZF| exact P6| reflexivity..| exact Pisr].
  + reflexivity.
  + cbn [is_length iset_mode]. exact HLEN.
Qed.

(** past NEEDBITS 16, from the common point         (the exact frame): length := hold (             ), state->head is
    NULL, flags & 512 (a2): off -> INITBITS (       ) -> mode := EXTRA (       ) -> EXTRA; on (wrap & 4) -> CRC2 of the
    hold into the hbuf and crc32 (        ..        ; B's UBSan bne at        ), check := that, INITBITS, the reloads,
    then         too *)
Lemma elB_tail : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_EL_T q ms -> ELT X (zx32 (wz (is_flags s))) r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 -> 16 <= ir_bits r ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM HLEN HB16.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (WR : 0 <= is_wrap s < 2^8) by (destruct Pw as [E|E]; rewrite E; lia).
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
    unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (W32R : 0 <= wrap32 (ir_hold r) < 2^32).
  { unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  clear Pw P4 P5 PFB.
  pose proof XO as XO0.
  destruct HL as (m & -> & HMEM & HA).
  unfold ELT in HQ. hred_in HQ. destruct HQ as (E1 & E29 & E15 & E12 & E25 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hdrW X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (hdrW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hdrW X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hdrW_client RT X Σ XO HS)]. }
  assert (AM2 : forall m', munch ((ix_Fr X + 32, ix_Fr X + 36) :: hdrW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' ((ix_Fr X + 32, ix_Fr X + 36) :: hdrW X) (ix_lo X) HA);
      [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_hb RT X Σ (hdrW X) XO HS (hdrW_client RT X Σ XO HS))]. }
  unfold hdrW in MU, AM, AM2.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold el_s1, hcrc_on. rewrite W4. cbn [Z.eqb negb andb].
  zhide.
  unfold PC_EL_T.
  (*        : the length's shadow; a0 := &length; sw s8 (length := hold) *)
  zrun_to 0xa2bf8.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zstep.
  (*        : the head pointer's shadow; a7 := s7; state->head (NULL); a1 := flags & 512 *)
  zrun_to 0xa2c18. zstep. rewrite Phd. if_true.
  zstep. rewrite ?EZ. zstep.
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: INITBITS (       ), mode := EXTRA (       ), into EXTRA *)
    rewrite ?H0. if_true.
    zrun_to 0xa3210.
    zstep. clear SEPNI SEPNO XOS XIS XSEP.
    eapply (EXCORE X (iset_mode (iset_length s (wrap32 (ir_hold r))) EXTRA) c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPh_intro; ired; try reflexivity; [ma_close_imem RT AF m c; try (first [apply le4_wrap32B| symmetry; apply le4_wrap32B])| exact (AM _ MU WM)].
    + unfold EXE, hhome; hred; repeat split; ireg.
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + split; [| exact (bk_ok_mode_hdr (iset_length s (wrap32 (ir_hold r))) EXTRA HBK ltac:(cbn [is_mode iset_length]; rewrite HM; reflexivity) eq_refl)].
      unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
    + reflexivity.
    + cbn [is_length iset_mode iset_length]. exact W32R.
  - (* the header crc (flags & 512, wrap & 4) *)
    br_false.   (* as A's elA_tail: the symbolic flags & 512 needs br_false, not if_false *)
    zrun_to 0xa2c6c.
    rd_subA GA 16%nat 0%nat 1%nat. zstep. clear RD.
    zstep. zstep.
    rewrite zx8_litB by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4.
    if_true.
    apply (id : _ -> hide _) in H1.
    clear SEPNI SEPNO XOS XIS XSEP.
    hb_prep RT AF X Σ m XO HS HA.
    assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).
    { first [ clear - XSt XLay XFr SRF; lia
            | pose proof (af_sp0_win RT AF Σ m HA) as SPW; rewrite SP0 in SPW; clear - SPW SRF XSt XFr; unfold STACK_WIN in *; lia ]. }
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (FAKc : ifake X mc)
        by (eapply ifake_munch; [exact FAK| exact MU| exact WM|]; clear - XSt XLay XAs XNo XFr SRF FSS FSA LOWSH; maW_cases; lia) end.
    destruct FAKc as (FK1c & (hb & FHB) & FSH). unfold ifake_sh in FSH.
    lazymatch type of MU with munch ?W ?ma ?mb =>
      assert (MU2 : munch ((ix_Fr X + 32, ix_Fr X + 36) :: W) ma mb)
        by (apply (munch_weaken W); [intros x O; cbn [outside] in O; exact (proj2 O)| exact MU]) end.
    clear MU. rename MU2 into MU.
    apply (id : _ -> hide _) in FSS.
    repeat match goal with Hs : ?a + ?b <= shad (ix_Fr X) \/ _ |- _ =>
      lazymatch a with il_As _ => fail | _ => apply (id : _ -> hide _) in Hs end end.
    apply (id : _ -> hide _) in Pi.
    (*        : a0 := -1; a1 := the hbuf; sb s8; B's UBSan bne *)
    zstep. zstep. zstep. rewrite ?le1_wz_anyB. try mem_after_store.
    zstep. br_true.
    (*        : a0 := hold >> 8; s5 := &check; s3 := its shadow; a1 := the hbuf; sb a0,1(a1) *)
    zstep. zstep. zstep. zstep. zstep. rewrite ?le1_wz_anyB. try mem_after_store.
    (*        : check's shadow; s6 := t4; a0 := check; a2 := 2; jal crc32 *)
    zrun_to 0xa31c0.
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        lazymatch goal with H : rw_cells bsegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: ?rest) |- _ =>
          pose proof (hb_bytes2 mc (ix_Fr X + 32) b0 b1 rest H) as BY2;
          eapply (hb_crcA RT AF Σ X mc (is_check s) [b0; b1]);
          [ exact XO | exact HS | exact (AM2 mc MU WM) | assumption
          | first [assumption| exact STK| eapply stk_wmono'; [exact STK| exact WM]]
          | first [exact FSH| assumption]
          | exact BY2 | cbn; lia | lia ] end end. }
    cbv beta. intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MUb & WMb & MI2 & STK2).
    rewrite ?EUB in MUb, STK2. rewrite (ret_pc_even 0xa31d0) by lia.
    lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast bsegs mc m2 MUb WMb end. clear MUb WMb.
    lazymatch goal with |- context [crc32_upd ?k ?l] =>
      replace (crc32_upd k l) with (crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
        by (cbn [map]; rewrite !byte_wrap8B; reflexivity) end.
    (*        : check's shadow; INITBITS; sd a0,0(s5) (check := crc); ra, a5, a7, t4 back;         mode := EXTRA *)
    zrun_to 0xa31e4.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    zstep. clear XOS XSEP.
    zrun_to 0xa3210.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    zstep. clear XOS XSEP.
    lazymatch goal with H : rw_cells bsegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
    change (is_check (iset_length s (wrap32 (ir_hold r)))) with (is_check s).
    assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
    assert (CKR : 0 <= crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] < 2^32).
    { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.crc32_upd_range. intros b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_rangeB. }
    eapply (EXCORE X _ c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPh_intro; ired; try reflexivity; [| exact (AM2 _ MU WM)].
      repeat match goal with Hs : hide (ix_Fr X + 64 <= _ \/ _) |- _ => unfold hide in Hs end.
      unfold hide in Pi.
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
      pose proof (xo_laysep _ XO) as XSEP.
      repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
      destruct XFr as (XFr1 & XFr2 & XFr3 & XFr4 & XFr5 & XFr6 & XFr7). apply (id : _ -> hide _) in XFr4.
      destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
      itr_groupsA MU WM.
      lazymatch goal with |- IMEM _ _ ?m1 =>
      lazymatch type of MU with munch ?W m m1 =>
        (* FINAL edition: with unit-d's header chain Required, itr_groupsA's own iwin row may already have carried GW to
           m1 (its side goal now closes), so the manual transport runs only if GW is still at m *)
        (lazymatch type of GW with
         | iwin _ m1 _ _ => idtac
         | _ =>
        apply (iwin_munch bsegs m m1 (ix_L X) _ W) in GW; [| exact MU |];
        [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb, ixP_wb; cbn [disjoint_from];
           repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
           pose proof (XFr7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
           clear - XFrW P2W; lia ]
         end);
        assert (FAK2 : ifake X m1);
        [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
          unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
          clear - XSt XLay XAs XNo XFr1 XFr2 XFr3 XFr4 XFr5 XFr6 SRF FSS FSA LOWSH; maW_cases; split; lia
        | hk_closeB RT AF X Σ m m1 MU WM XO HS HA FAK2; try (first [apply le4_wrap32B| symmetry; apply le4_wrap32B]) ]
      end end.
    + unfold EXE, hhome; hred; repeat split; ireg.
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + split; [| exact (bk_ok_mode_hdr _ EXTRA HBK ltac:(cbn [is_mode iset_check iset_length]; rewrite HM; reflexivity) eq_refl)].
      unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold EXTRA, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| cbn [is_check iset_mode iset_check iset_length]; exact CKR| reflexivity..| exact Pisr].
    + reflexivity.
    + cbn [is_length iset_mode iset_check iset_length]. exact W32R.
Qed.

(** from the loop's exit         (the frame still r0's): sd t0,536 (next := r's), s7 := have, a5 := &mode, then the
    common point         *)
Lemma elB_tail1 : forall X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_EL_J q ms -> ELQB X (zx32 (wz (is_flags s))) r q -> pulled r0 r ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 -> 16 <= ir_bits r ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_EXTRA (mkW (iset_mode (el_s1 s (ir_hold r)) EXTRA) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ HPL0 XO HS HREGS HP HM HLEN HB16.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH. clear Pw P4 P5 PFB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  destruct HL as (m & -> & HMEM & HA). unfold ELQB in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E12 & E5 & E13 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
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
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_EL_J.
  zrun_to PC_EL_T.
  eapply (elB_tail X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPh_intro; try reflexivity; [ma_close_imem RT AF m c| exact (AM _ MU WM)]
    | unfold ELT; hred; repeat split; ireg
    | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HLEN | exact HB16 ].
Qed.

(** after the NEEDBITS 16 loop: the leave, or the tail through elB_tail1 *)
Lemma elB_after : forall X s c r Σ ms,
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  Z.land (is_flags s) 1024 <> 0 ->
  NBGq RT X Σ s c r (NEEDBITS 16 (mkW s c r)) PC_EL_J (ELQB X (zx32 (wz (is_flags s)))) ms ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r Σ ms XO HS HREGS HP HM HLEN F1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_EXLEN_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  rewrite (arm_EXLEN_run s c r r1 F1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
  assert (HP1 : PATGz X (mkW s c r1)).
  { split; [eapply Zg_infl_defs.PATGz_pulled; [exact (proj1 HP)| exact HPL| intros E; rewrite HM in E; discriminate E]| exact (proj2 HP)]. }
  exact (elB_tail1 X s c r r1 Σ q1 ms HJ HQ1 HPL XO HS HREGS1 HP1 HM HLEN HB16).
Qed.

(** FEXTRA on from         (OS's tail, or EXLEN's own bltu): the loop, then elB_after.  This is OS's ELON. *)
Lemma elB_on0 : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_EL_P0 q ms -> ELE X r q -> h12 q = zx32 (wz (is_flags s)) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  Z.land (is_flags s) 1024 <> 0 -> ir_bits r < 16 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HE E12 XO HS HREGS HP HM HLEN F1 HB.
  eapply evt_cut; [exact (elB_lp0 RT AF X s c r Σ q ms HL HE E12 XO HS HREGS HP HB)|].
  intros ms1 HNB. exact (elB_after X s c r Σ ms1 XO HS HREGS HP HM HLEN F1 HNB).
Qed.

(** EXLEN from its arm entry        : the flags' shadow, s7 := have, lwu a2 (flags), flags & 1024: off ->        
    (elB_skip0); on ->        : bits > 15 -> the              at once, else         (elB_on0) *)
Lemma elB_core : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_EXLEN x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = EXLEN -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_EXLEN (mkW s c r)) ms' /\ LINV X (wof (arm_EXLEN (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & _).
  cbn [w_s w_c w_r Z_infl_defs.ix_input Z_infl_defs.ix_hasw ixP] in *.
  assert (GZF : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  assert (GZ : 0 < is_flags s < 65536) by exact (proj1 GZF).
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_EXLEN.
  zrun_to 0xa1914. zstep. rewrite ?EZ.
  destruct (Z.eqb_spec (Z.land (is_flags s) 1024) 0) as [F0|F1].
  - (* FEXTRA off:         *)
    br_false. unfold hide in RH.
    rewrite (arm_EXLEN_skip_run s c r F0).
    eapply (elB_skip0 X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold ELE; hred; repeat split; reflexivity
      | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact GZF | exact HLEN ].
  - (* FEXTRA on:                              *)
    assert (L1024 : 0 <= Z.land (is_flags s) 1024 <= 1024).
    { split; [apply Z.land_nonneg; right; lia|]. rewrite (Zn_gzh_kit.land_pow2' (is_flags s) 10 1024) by (reflexivity || lia).
      destruct (Z.testbit (is_flags s) 10); lia. }
    br_true. zstep. zstep. br_cases KB; unfold hide in RH.
    + (* bits > 15: the              at once *)
      assert (EN : NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r)).
      { rewrite Zg_infl_defs.NB_top, (Zg_infl_defs.NB_done 8 16 s c r) by lia. reflexivity. }
      rewrite (arm_EXLEN_run s c r r F1 EN).
      eapply (elB_tail X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold ELT; hred; repeat split; reflexivity
        | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HLEN | lia ].
    + (* bits <= 15:         *)
      eapply (elB_on0 X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold ELE; hred; repeat split; reflexivity
        | hred; reflexivity
        | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HLEN | exact F1 | lia ].
Qed.

(** EXLEN at B's header-arm statement; EXTRA's core EXCORE is the Section's named hypothesis until row 6 lands *)
Lemma arm_EXLEN_okzB : forall flush, arm_stmtzA RT flush EXLEN PC_EXLEN arm_EXLEN.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  exact (elB_core X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN).
Qed.

End B_EL.
