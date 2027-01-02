(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    crc32 chain onto the 1.4 round-trip image (                     code +0xec, two addi words re-read) of live ZL2C/S1/S0Fuzz_crc2.v md5                                  *)
(** * ZL2C.S1.S0Fuzz_crc2: crc32 on rt292 with the buffer below crc32's frame OR at or above the caller's sp

                            (              , row N6): inflate's gzip header checks (CRC2 / CRC4) store 2 or 4 bytes
    in inflate's own frame (sp + 116) and call crc32 on them.  [S0FuzzIface.S0_crc32_stmt] asks the buffer to lie
    below crc32's 80-byte frame ([adr + len <= usp - 80]); all the walk needs is that the frame [usp - 80, usp) and
    the buffer are apart, so here the premise is [adr + len <= usp - 80 \/ usp <= adr].  The proofs are
    [S0Fuzz_crc.s0_crc32_z] / [s0_crc32] text for text, with [bytes_at_frame1] replaced by [bytes_at_frame2] below
    (the buffer on either side of the frame).  NEW file; nothing frozen changes. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  ubsan_halts.World.SrcO_zlib_compress_roundtrip_full_fuzzer_repro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.PropExec
  ubsan_halts.GzW.S1.CatExec ubsan_halts.GzW.S1.CatSim ubsan_halts.GzW.S1.SeqExec ubsan_halts.GzW.S1.StepTac
  ubsan_halts.GzW.S1.Hoare ubsan_halts.GzW.S1.WalkTac ubsan_halts.GzW.S1.StoreOk ubsan_halts.GzW.S1.Frame
  ubsan_halts.GzW.S1.RefMemcpyLib ubsan_halts.GzW.S1.AgentLib ubsan_halts.GzW.S1.SumWalkTac ubsan_halts.GzW.S1.FuzzLib
  ubsan_halts.GzW.S1.FuzzZ ubsan_halts.GzW.S1.FuzzCk ubsan_halts.GzW.S1.FuzzMem ubsan_halts.GzW.S1.FuzzCrcLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.S1.S0FuzzBase
  ubsan_halts.ZL2C.S1.S0Fuzz_code ubsan_halts.ZL2C.S1.S0FuzzIface ubsan_halts.ZL2C.S1.S0Fuzz_crcA
  ubsan_halts.ZL2C.S1.S0Fuzz_crcB ubsan_halts.ZL2C.S1.S0Fuzz_crcC ubsan_halts.ZL2C.S1.S0Fuzz_crcD
  ubsan_halts.ZL2C.S1.S0Fuzz_crc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.cks.CkTables
  ubsan_halts.GzW.S1.cks.CkModel ubsan_halts.GzW.S1.cks.CkMathCrc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.

(* [bytes_at_frame2]: FuzzMem's bytes_at_frame1 with the bytes on either side of the frame, in its own file *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2C.S1.FrameMem2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.GzW.S1.LiaFast.

Section GFX.
Context {fx : FPState}.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
#[local] Abbreviation W8 v := (word_to_le_bytes 8 v). (* S0Fuzz_crc's local abbreviation, l.159 *)

Definition S0_crc32_z_stmt2 : Prop :=
  forall regs m rom (retw : word) (usp c adr len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> 0 <= len -> adr + len < 2 ^ 64 -> 80 <= usp < 2 ^ 64 ->
    store_ok RSEGS m (Z_to_bv 64 (usp - 80)) 80 = true ->
    (1 <= len -> adr + len <= usp - 80 \/ usp <= adr) ->
    img_ok m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps RSEGS (mkst regs ((symaddr Symbols.Plain.s_crc32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 80), 80%Z)].

Definition S0_crc32_stmt2 : Prop :=
  forall regs m rom (retw : word) (usp c adr v len : Z),
    getr regs 1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 usp ->
    getr regs 10 = Z_to_bv 64 c -> getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 v ->
    0 <= v < 2 ^ 64 -> v mod 2 ^ 32 = len ->
    0 <= c < 2 ^ 64 -> 1 <= adr -> adr + len < 2 ^ 64 -> 80 <= usp < 2 ^ 64 ->
    store_ok RSEGS m (Z_to_bv 64 (usp - 80)) 80 = true ->
    (1 <= len -> adr + len <= usp - 80 \/ usp <= adr) ->
    img_ok m ->
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    exists r m',
      msteps RSEGS (mkst regs ((symaddr Symbols.Plain.s_crc32) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (crc32_z_model adr c (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 80), 80%Z)].

Ltac kb_chain2 :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto]))
    end.

(** [S0Fuzz_crc.s0_crc32_z], text for text; the one change is the last model step's frame lemma *)
Theorem s0_crc32_z2 : S0_crc32_z_stmt2.
Proof.
  unfold S0_crc32_z_stmt2.
  intros regs m rom retw usp c adr len R1 Hret R2 R10 R11 R12 Hc Hadr Hlen Hnw Husp Hstk Hapart Himg Hrd.
  change (2 ^ 64) with two64 in Hc, Hnw, Husp.
  set (M := m9 m usp regs).
  assert (HMi : img_ok M) by (apply m9_img; [lia | exact Hstk | exact Himg]).
  assert (HMr : forall i, 0 <= i < len -> exists b : byte, rdn RSEGS M (Z_to_bv 64 (adr + i)) 1 = Some [b])
    by (apply (readable_grows RSEGS m M adr len (m9_grows m usp regs) Hrd)).
  assert (Hfm : frame_mod m M [(Z_to_bv 64 (usp - 80), 80%Z)]) by (apply m9_frame; lia).
  destruct (pro_run regs m rom usp c adr len R2 R10 R11 R12 Husp Hstk) as (r1 & M1 & S2 & S14 & S10 & S11 & S12 & S13 & K1).
  fold M in M1.
  destruct (body_run M rom adr len HMi HMr Hnw ltac:(lia) Hlen r1 c S14 S10 S11 S12 S13) as (r2 & M2 & T14 & T13 & K2).
  assert (T1 : getr r2 1 = retw) by (kb_chain2; exact R1).
  assert (T2 : getr r2 2 = Z_to_bv 64 (usp - 80)) by (kb_chain2; exact S2).
  assert (E8 : rdn RSEGS M (Z_to_bv 64 (usp - 8)) 8 = Some (W8 (getr regs 8))) by (subst M; unfold m9; rdn_solve).
  assert (E9 : rdn RSEGS M (Z_to_bv 64 (usp - 16)) 8 = Some (W8 (getr regs 9))) by (subst M; unfold m9; rdn_solve).
  assert (E18 : rdn RSEGS M (Z_to_bv 64 (usp - 24)) 8 = Some (W8 (getr regs 18))) by (subst M; unfold m9; rdn_solve).
  assert (E19 : rdn RSEGS M (Z_to_bv 64 (usp - 32)) 8 = Some (W8 (getr regs 19))) by (subst M; unfold m9; rdn_solve).
  assert (E20 : rdn RSEGS M (Z_to_bv 64 (usp - 40)) 8 = Some (W8 (getr regs 20))) by (subst M; unfold m9; rdn_solve).
  assert (E21 : rdn RSEGS M (Z_to_bv 64 (usp - 48)) 8 = Some (W8 (getr regs 21))) by (subst M; unfold m9; rdn_solve).
  assert (E22 : rdn RSEGS M (Z_to_bv 64 (usp - 56)) 8 = Some (W8 (getr regs 22))) by (subst M; unfold m9; rdn_solve).
  assert (E23 : rdn RSEGS M (Z_to_bv 64 (usp - 64)) 8 = Some (W8 (getr regs 23))) by (subst M; unfold m9; rdn_solve).
  assert (E24 : rdn RSEGS M (Z_to_bv 64 (usp - 72)) 8 = Some (W8 (getr regs 24))) by (subst M; unfold m9; rdn_solve).
  destruct (epi_run r2 M rom retw usp _ _ _ _ _ _ _ _ _ _ T1 Hret T2 T14 T13 Husp E8 E9 E18 E19 E20 E21 E22 E23 E24)
    as (r3 & M3 & U10 & U2 & U8 & U9 & U18 & U19 & U20 & U21 & U22 & U23 & U24 & K3).
  exists r3, M. split; [|split; [|split]].
  - stepb_ft F_1b2c4 D_1b2c4 ltac:(rwR; rewrite zc_eq by lia; apply Z.eqb_neq; lia).
    eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
  - rewrite U10, (crcT_model M adr len Hlen c).
    destruct (Z.eq_dec len 0) as [-> | Hnz]; [reflexivity|].
    (* the one change: the buffer is below the frame or at or above sp *)
    rewrite (bytes_at_frame2 RSEGS m M (Z.to_nat len) adr (usp - 80) 80 Hfm) by lia. reflexivity.
  - intros rr Hin. cbv [callee_saved In] in Hin.
    repeat (destruct Hin as [<- | Hin]);
      first [ rewrite U2; symmetry; exact R2
            | kb_chain2; first [ reflexivity | assumption ]
            | assumption
            | destruct Hin ].
  - exact Hfm.
Qed.

(** [S0Fuzz_crc.s0_crc32], text for text, over [s0_crc32_z2] *)
Theorem s0_crc32_2 : S0_crc32_stmt2.
Proof.
  unfold S0_crc32_stmt2.
  intros regs m rom retw usp c adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Hc Hadr Hnw Husp Hstk Hapart Himg Hrd.
  pose proof (mod32_range v) as Hl. change (2 ^ 32) with two32 in Hvl. rewrite Hvl in Hl.
  assert (PRE : exists r, msteps RSEGS (mkst regs ((symaddr Symbols.Plain.s_crc32) : word) m rom) (mkst r ((symaddr Symbols.Plain.s_crc32_z) : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 10 = Z_to_bv 64 c
               /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len /\ keeps_cs regs r)).
  { eexists. split.
    - stepz F_1b928 D_1b928. stepz F_1b92c D_1b92c. rewrite Hvl.
      stepz F_1b930 D_1b930.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity. apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps. }
  destruct PRE as (r1 & M1 & S1 & S2 & S10 & S11 & S12 & K1).
  destruct (s0_crc32_z2 r1 m rom retw usp c adr len S1 Hret S2 S10 S11 S12 Hc Hadr ltac:(lia) Hnw Husp Hstk Hapart Himg Hrd)
    as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split; [| exact F2].
  eapply keeps_cs_trans; [exact K1 | exact K2].
Qed.
End GFX.
