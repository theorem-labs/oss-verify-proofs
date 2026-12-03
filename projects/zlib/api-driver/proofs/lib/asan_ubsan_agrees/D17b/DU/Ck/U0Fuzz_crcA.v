(* reloc14 0221088b19e82992e245a3a569951795 *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file        zu0      nu0 from                                        
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]














 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

(** registers never written between prologue and epilogue of u0's crc32_z: sp gp tp
    (ra and all of s0..s11 are scratch here; the epilogue reloads them) *)
Definition UKB : list reg := [2; 3; 4]%bv.

(** branch conditions over Z-spelled registers, with literal negative
    operands ([li a3,-1] etc.) folded modulo 2^64 *)
End FXG.
Ltac zcond :=
  rwR; rewrite ?zc_ltu_mod, ?zc_eq_mod;
  repeat match goal with
    | |- context [?a mod two64] =>
        lazymatch a with
        | Zneg _ => let v := eval vm_compute in (a mod two64) in change (a mod two64) with v
        | _ => rewrite (mod_small_64 a) by lia
        end
    end;
  first [ apply Z.ltb_lt | apply Z.ltb_ge | apply Z.eqb_eq | apply Z.eqb_neq | reflexivity ]; lia.
Section FXG. Context {fx : FPState}.

Section CRCA.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  Lemma rd1 : forall a, adr0 <= a < adr0 + len0 ->
    exists b : byte, rdn USEGS m (Z_to_bv 64 a) 1 = Some [b] /\ Z_to_bv 64 (bv_unsigned b) = Z_to_bv 64 (BA a).
  Proof.
    intros a Ha. destruct (Hrd (a - adr0) ltac:(lia)) as [b Hb].
    replace (adr0 + (a - adr0)) with a in Hb by lia.
    exists b. split; [exact Hb |]. rewrite (rdn_byte_at_v USEGS m a b Hb), Hba by lia. reflexivity.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Lemma rng32_64 : forall x, 0 <= x < two32 -> 0 <= x < two64.
  Proof. intros. lia. Qed.
  Ltac crc_rng := first [ assumption | apply crc_byte_range; crc_rng | apply crc_bytes_range; crc_rng
                         | apply rng32_64; crc_rng | lia ].

  Ltac lbu_pl F D Hb Eb :=
    chain_step;
    [ reflexivity
    | eapply step_lbu; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hb with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hb ]
    | step_simpl; gres; rewrite Eb ].

  Ltac lwu_ctab F D idx :=
    chain_step;
    [ reflexivity
    | eapply step_lwu with (v := Z_to_bv 64 (ctab idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (CTAB + 4 * idx) by (unfold CTAB; lia) end;
        apply rd_ctab; [exact Himg | apply land_255_range]
      | apply ctab_bs_v; apply land_255_range ]
    | step_simpl; gres ].

  Ltac srli8 F D cv := stepi F D; znorm; rewrite (zv_srli cv 8) by crc_rng.

  Ltac fold_crc :=
    match goal with |- context [Z_to_bv 64 (Z.lxor (Z.shiftr ?c 8) (ctab (Z.land (Z.lxor ?b ?c) 255)))] =>
      change (Z.lxor (Z.shiftr c 8) (ctab (Z.land (Z.lxor b c) 255))) with (crc_byte c b) end.

  (** trap branch not taken *)
  Ltac notrap F D := stepb_ft F D ltac:(zcond).

  (* ===================================================================== *)
  (** ** errmsgstr+0x4a8: the final byte loop, a1 = cursor, a2 = end pointer, a3 = -1 *)
  (* ===================================================================== *)

  Lemma t1u_body : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) ->
    0 <= c < two32 -> adr0 <= a < adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x700)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x72c)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 1) /\ getr r 16 = Z_to_bv 64 (a + 1)
      /\ getr r 14 = Z_to_bv 64 (crc_byte c (BA a)) /\ getr r 13 = Z_to_bv 64 (-1)
      /\ getr r 12 = getr regs 12
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a R10 R11 R14 R13 Hc Ha.
    destruct (rd1 a Ha) as (b & Hb & Eb).
    eexists. split.
    - notrap F_crc32_z_x700 D_crc32_z_x700.
      lbu_pl F_crc32_z_x704 D_crc32_z_x704 Hb Eb.
      stepz F_crc32_z_x708 D_crc32_z_x708. stepz F_crc32_z_x70c D_crc32_z_x70c. stepz F_crc32_z_x710 D_crc32_z_x710. stepz F_crc32_z_x714 D_crc32_z_x714.
      lwu_ctab F_crc32_z_x718 D_crc32_z_x718 (Z.land (Z.lxor (BA a) c) 255).
      stepz F_crc32_z_x71c D_crc32_z_x71c.
      srli8 F_crc32_z_x720 D_crc32_z_x720 c.
      stepz F_crc32_z_x724 D_crc32_z_x724. fold_crc.
      stepz F_crc32_z_x728 D_crc32_z_x728.
      apply mst_refl.
    - post.
  Qed.

  Lemma t1u_loop : forall (k : nat) regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 12 = Z_to_bv 64 (a + Z.of_nat (S k)) ->
    0 <= c < two32 -> adr0 <= a -> a + Z.of_nat (S k) <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x700)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x730)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (S k)))
      /\ lkeeps UKB regs r.
  Proof.
    induction k as [|k IH]; intros regs c a R10 R11 R14 R13 R12 Hc Ha Hk.
    - destruct (t1u_body regs c a R10 R11 R14 R13 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S13 & S12 & K1).
      rewrite R12 in S12.
      eexists. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_crc32_z_x72c D_crc32_z_x72c ltac:(zcond).
        apply mst_refl.
      + gres. rewrite S14. cbn [bl]. rewrite crc_bytes_cons, crc_bytes_nil. reflexivity.
      + solve_kb.
    - destruct (t1u_body regs c a R10 R11 R14 R13 Hc ltac:(lia)) as (r1 & M1 & S10 & S11 & S16 & S14 & S13 & S12 & K1).
      rewrite R12 in S12.
      assert (S12' : getr r1 12 = Z_to_bv 64 (a + 1 + Z.of_nat (S k))) by (rewrite S12; zbv).
      destruct (IH r1 (crc_byte c (BA a)) (a + 1) S10 S11 S14 S13 S12' ltac:(crc_rng) ltac:(lia) ltac:(lia))
        as (r2 & M2 & T14 & K2).
      exists r2. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_crc32_z_x72c D_crc32_z_x72c ltac:(zcond).
        exact M2.
      + rewrite T14. cbn [bl]. rewrite crc_bytes_cons. reflexivity.
      + solve_kb.
  Qed.

  (* ===================================================================== *)
  (** ** errmsgstr+0x33c: the 8-bytes-per-iteration loop                            *)
  (* ===================================================================== *)

  (** pointer checks, bytes 0..3 (errmsgstr+0x33c -> errmsgstr+0x3f8); a7 keeps the block start *)
  Lemma t8u_h1 : forall regs (c a : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 (-2) ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x594)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x650)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 7) /\ getr r 17 = Z_to_bv 64 a
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2))) (BA (a + 3)))
      /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 (-2)
      /\ getr r 12 = getr regs 12 /\ getr r 16 = getr regs 16
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a R10 R11 R14 R13 R15 Hc Ha Ha8.
    destruct (rd1 a ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (a + 1) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (a + 2) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (a + 3) ltac:(lia)) as (b3 & Hb3 & Eb3).
    eexists. split.
    - notrap F_crc32_z_x594 D_crc32_z_x594.
      stepz F_crc32_z_x598 D_crc32_z_x598.
      stepz F_crc32_z_x59c D_crc32_z_x59c. notrap F_crc32_z_x5a0 D_crc32_z_x5a0.
      stepz F_crc32_z_x5a4 D_crc32_z_x5a4. notrap F_crc32_z_x5a8 D_crc32_z_x5a8.
      stepz F_crc32_z_x5ac D_crc32_z_x5ac. notrap F_crc32_z_x5b0 D_crc32_z_x5b0.
      stepz F_crc32_z_x5b4 D_crc32_z_x5b4. notrap F_crc32_z_x5b8 D_crc32_z_x5b8.
      stepz F_crc32_z_x5bc D_crc32_z_x5bc. notrap F_crc32_z_x5c0 D_crc32_z_x5c0. notrap F_crc32_z_x5c4 D_crc32_z_x5c4.
      stepz F_crc32_z_x5c8 D_crc32_z_x5c8. notrap F_crc32_z_x5cc D_crc32_z_x5cc.
      lbu_pl F_crc32_z_x5d0 D_crc32_z_x5d0 Hb0 Eb0.
      lbu_pl F_crc32_z_x5d4 D_crc32_z_x5d4 Hb1 Eb1.
      lbu_pl F_crc32_z_x5d8 D_crc32_z_x5d8 Hb2 Eb2.
      lbu_pl F_crc32_z_x5dc D_crc32_z_x5dc Hb3 Eb3.
      stepz F_crc32_z_x5e0 D_crc32_z_x5e0. stepz F_crc32_z_x5e4 D_crc32_z_x5e4. stepz F_crc32_z_x5e8 D_crc32_z_x5e8. stepz F_crc32_z_x5ec D_crc32_z_x5ec.
      lwu_ctab F_crc32_z_x5f0 D_crc32_z_x5f0 (Z.land (Z.lxor (BA a) c) 255).
      srli8 F_crc32_z_x5f4 D_crc32_z_x5f4 c.
      stepz F_crc32_z_x5f8 D_crc32_z_x5f8. fold_crc.
      stepz F_crc32_z_x5fc D_crc32_z_x5fc. stepz F_crc32_z_x600 D_crc32_z_x600. stepz F_crc32_z_x604 D_crc32_z_x604. stepz F_crc32_z_x608 D_crc32_z_x608.
      lwu_ctab F_crc32_z_x60c D_crc32_z_x60c (Z.land (Z.lxor (BA (a + 1)) (crc_byte c (BA a))) 255).
      srli8 F_crc32_z_x610 D_crc32_z_x610 (crc_byte c (BA a)).
      stepz F_crc32_z_x614 D_crc32_z_x614. fold_crc.
      stepz F_crc32_z_x618 D_crc32_z_x618. stepz F_crc32_z_x61c D_crc32_z_x61c. stepz F_crc32_z_x620 D_crc32_z_x620. stepz F_crc32_z_x624 D_crc32_z_x624.
      lwu_ctab F_crc32_z_x628 D_crc32_z_x628 (Z.land (Z.lxor (BA (a + 2)) (crc_byte (crc_byte c (BA a)) (BA (a + 1)))) 255).
      srli8 F_crc32_z_x62c D_crc32_z_x62c (crc_byte (crc_byte c (BA a)) (BA (a + 1))).
      stepz F_crc32_z_x630 D_crc32_z_x630. fold_crc.
      stepz F_crc32_z_x634 D_crc32_z_x634. stepz F_crc32_z_x638 D_crc32_z_x638. stepz F_crc32_z_x63c D_crc32_z_x63c. stepz F_crc32_z_x640 D_crc32_z_x640.
      lwu_ctab F_crc32_z_x644 D_crc32_z_x644 (Z.land (Z.lxor (BA (a + 3)) (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2)))) 255).
      srli8 F_crc32_z_x648 D_crc32_z_x648 (crc_byte (crc_byte (crc_byte c (BA a)) (BA (a + 1))) (BA (a + 2))).
      stepz F_crc32_z_x64c D_crc32_z_x64c. fold_crc.
      apply mst_refl.
    - post.
  Qed.

  (** bytes 4..7 and the pointer/length updates (errmsgstr+0x3f8 -> errmsgstr+0x480) *)
  Lemma t8u_h2 : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 (a + 7) -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x650)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x6d8)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_byte (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))) (BA (a + 7)))
      /\ getr r 13 = getr regs 13 /\ getr r 15 = getr regs 15 /\ getr r 16 = getr regs 16 /\ getr r 17 = getr regs 17
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Ha8.
    destruct (rd1 (a + 4) ltac:(lia)) as (b0 & Hb0 & Eb0).
    destruct (rd1 (a + 5) ltac:(lia)) as (b1 & Hb1 & Eb1).
    destruct (rd1 (a + 6) ltac:(lia)) as (b2 & Hb2 & Eb2).
    destruct (rd1 (a + 7) ltac:(lia)) as (b3 & Hb3 & Eb3).
    eexists. split.
    - lbu_pl F_crc32_z_x650 D_crc32_z_x650 Hb0 Eb0.
      lbu_pl F_crc32_z_x654 D_crc32_z_x654 Hb1 Eb1.
      lbu_pl F_crc32_z_x658 D_crc32_z_x658 Hb2 Eb2.
      lbu_pl F_crc32_z_x65c D_crc32_z_x65c Hb3 Eb3.
      stepz F_crc32_z_x660 D_crc32_z_x660. stepz F_crc32_z_x664 D_crc32_z_x664. stepz F_crc32_z_x668 D_crc32_z_x668. stepz F_crc32_z_x66c D_crc32_z_x66c.
      lwu_ctab F_crc32_z_x670 D_crc32_z_x670 (Z.land (Z.lxor (BA (a + 4)) c) 255).
      srli8 F_crc32_z_x674 D_crc32_z_x674 c.
      stepz F_crc32_z_x678 D_crc32_z_x678. fold_crc.
      stepz F_crc32_z_x67c D_crc32_z_x67c. stepz F_crc32_z_x680 D_crc32_z_x680. stepz F_crc32_z_x684 D_crc32_z_x684. stepz F_crc32_z_x688 D_crc32_z_x688.
      lwu_ctab F_crc32_z_x68c D_crc32_z_x68c (Z.land (Z.lxor (BA (a + 5)) (crc_byte c (BA (a + 4)))) 255).
      srli8 F_crc32_z_x690 D_crc32_z_x690 (crc_byte c (BA (a + 4))).
      stepz F_crc32_z_x694 D_crc32_z_x694. fold_crc.
      stepz F_crc32_z_x698 D_crc32_z_x698. stepz F_crc32_z_x69c D_crc32_z_x69c. stepz F_crc32_z_x6a0 D_crc32_z_x6a0. stepz F_crc32_z_x6a4 D_crc32_z_x6a4.
      lwu_ctab F_crc32_z_x6a8 D_crc32_z_x6a8 (Z.land (Z.lxor (BA (a + 6)) (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5)))) 255).
      srli8 F_crc32_z_x6ac D_crc32_z_x6ac (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))).
      stepz F_crc32_z_x6b0 D_crc32_z_x6b0. fold_crc.
      stepz F_crc32_z_x6b4 D_crc32_z_x6b4. stepz F_crc32_z_x6b8 D_crc32_z_x6b8. stepz F_crc32_z_x6bc D_crc32_z_x6bc. stepz F_crc32_z_x6c0 D_crc32_z_x6c0.
      lwu_ctab F_crc32_z_x6c4 D_crc32_z_x6c4 (Z.land (Z.lxor (BA (a + 7)) (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6)))) 255).
      stepz F_crc32_z_x6c8 D_crc32_z_x6c8.
      srli8 F_crc32_z_x6cc D_crc32_z_x6cc (crc_byte (crc_byte (crc_byte c (BA (a + 4))) (BA (a + 5))) (BA (a + 6))).
      stepz F_crc32_z_x6d0 D_crc32_z_x6d0. fold_crc.
      stepz F_crc32_z_x6d4 D_crc32_z_x6d4.
      apply mst_refl.
    - post.
  Qed.

  Lemma bl8 : forall a, bl BA a 8 = [BA a; BA (a + 1); BA (a + 2); BA (a + 3); BA (a + 4); BA (a + 5); BA (a + 6); BA (a + 7)].
  Proof.
    intros a. cbn [bl].
    repeat match goal with
           | |- (_ :: _) = (_ :: _) => apply (f_equal2 (@cons Z))
           | |- BA _ = BA _ => apply (f_equal BA); lia
           | |- @nil _ = @nil _ => reflexivity
           end.
  Qed.

  Lemma t8u_iter : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 (-2) ->
    0 <= c < two32 -> adr0 <= a -> a + 8 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x594)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x6d8)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8) /\ getr r 12 = Z_to_bv 64 (n - 8)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a 8))
      /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 (-2) /\ getr r 16 = getr regs 16
      /\ getr r 17 = Z_to_bv 64 a
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 R13 R15 Hc Ha Ha8.
    destruct (t8u_h1 regs c a R10 R11 R14 R13 R15 Hc Ha Ha8) as (r1 & M1 & S10 & S11 & S17 & S14 & S13 & S15 & S12 & S16 & K1).
    rewrite R12 in S12.
    destruct (t8u_h2 r1 _ a n S10 S11 S14 S12 ltac:(crc_rng) Ha Ha8) as (r2 & M2 & T10 & T11 & T12 & T14 & T13 & T15 & T16 & T17 & K2).
    exists r2. split; [eapply msteps_trans; [exact M1 | exact M2]|].
    rewrite T13, T15, T16, T17, S13, S15, S16, S17. repeat split; try assumption; try reflexivity.
    - rewrite T14, bl8, crc_bytes8. reflexivity.
    - solve_kb.
  Qed.

  (** the loop incl. the exit fix-up [addi a1,a7,8]: errmsgstr+0x33c -> errmsgstr+0x488 *)
  Lemma t8u_loop : forall (q : nat) regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n -> getr regs 13 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 (-2) ->
    getr regs 16 = Z_to_bv 64 7 ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 ->
    (1 <= q)%nat -> 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x594)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x6e0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 (a + 8 * Z.of_nat q)
      /\ getr r 12 = Z_to_bv 64 (n - 8 * Z.of_nat q)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (8 * q)))
      /\ lkeeps UKB regs r.
  Proof.
    induction q as [|q IH]; intros regs c a n R10 R11 R14 R12 R13 R15 R16 Hc Ha Han Hq Hn; [lia|].
    destruct (t8u_iter regs c a n R10 R11 R14 R12 R13 R15 Hc Ha ltac:(lia))
      as (r1 & M1 & S10 & S11 & S12 & S14 & S13 & S15 & S16 & S17 & K1).
    rewrite R16 in S16.
    destruct (Nat.eq_dec q 0) as [-> | Hq'].
    - eexists. split; [|split; [|split; [|split; [|split]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_crc32_z_x6d8 D_crc32_z_x6d8 ltac:(zcond).
        stepz F_crc32_z_x6dc D_crc32_z_x6dc.
        apply mst_refl.
      + post.
      + post.
      + post.
      + gres. rewrite S14. change (8 * 1)%nat with 8%nat. reflexivity.
      + solve_kb.
    - destruct (IH r1 (crc_bytes c (bl BA a 8)) (a + 8) (n - 8) S10 S11 S14 S12 S13 S15 S16 ltac:(crc_rng) ltac:(lia) ltac:(lia)
                  ltac:(lia) ltac:(lia)) as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
      exists r2. split; [|split; [|split; [|split; [|split]]]].
      + eapply msteps_trans; [exact M1|].
        stepb_tk F_crc32_z_x6d8 D_crc32_z_x6d8 ltac:(zcond).
        exact M2.
      + exact T10.
      + rewrite T11. zbv.
      + rewrite T12. zbv.
      + rewrite T14. replace (8 * S q)%nat with (8 + 8 * q)%nat by lia.
        rewrite bl_app, crc_bytes_app. change (Z.of_nat 8) with 8. reflexivity.
      + solve_kb.
  Qed.

  (** errmsgstr+0x488 -> errmsgstr+0x4d8: end pointer (overflow-safe) and the final byte loop *)
  Lemma tailBu_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x6e0)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x730)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Han Hn.
    destruct (Z.eq_dec n 0) as [-> | Hnz].
    - eexists. split; [|split].
      + stepb_tk F_crc32_z_x6e0 D_crc32_z_x6e0 ltac:(zcond).
        apply mst_refl.
      + rewrite R14. change (Z.to_nat 0) with 0%nat. rewrite crc_bytes_nil. reflexivity.
      + solve_kb.
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_crc32_z + 0x700)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 13 = Z_to_bv 64 (-1)
                         /\ getr r 12 = Z_to_bv 64 (a + Z.of_nat (S (Z.to_nat (n - 1))))
                         /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepb_ft F_crc32_z_x6e0 D_crc32_z_x6e0 ltac:(zcond).
          stepz F_crc32_z_x6e4 D_crc32_z_x6e4.
          stepz F_crc32_z_x6e8 D_crc32_z_x6e8.
          stepb_ft F_crc32_z_x6ec D_crc32_z_x6ec ltac:(rwR; rewrite zc_ltu_mod, lxor_m1_64, mod_small_64 by lia; apply Z.ltb_ge; unfold ONES64; lia).
          stepz F_crc32_z_x6f0 D_crc32_z_x6f0.
          stepz F_crc32_z_x6f4 D_crc32_z_x6f4.
          stepz F_crc32_z_x6f8 D_crc32_z_x6f8.
          stepz F_crc32_z_x6fc D_crc32_z_x6fc.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S13 & S12 & K1).
      destruct (t1u_loop (Z.to_nat (n - 1)) r1 c a S10 S11 S14 S13 S12 Hc Ha ltac:(lia)) as (r2 & M2 & T14 & K2).
      exists r2. split; [exact M2|]. split; [|solve_kb].
      rewrite T14. replace (S (Z.to_nat (n - 1))) with (Z.to_nat n) by lia. reflexivity.
  Qed.

  (** the whole tail: errmsgstr+0x328 -> errmsgstr+0x4d8 *)
  Lemma tailu_run : forall regs (c a n : Z),
    getr regs 10 = Z_to_bv 64 CTAB -> getr regs 11 = Z_to_bv 64 a -> getr regs 14 = Z_to_bv 64 c ->
    getr regs 12 = Z_to_bv 64 n ->
    0 <= c < two32 -> adr0 <= a -> a + n <= adr0 + len0 -> 0 <= n ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x580)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x730)) : word) m rom)
      /\ getr r 14 = Z_to_bv 64 (crc_bytes c (bl BA a (Z.to_nat n)))
      /\ lkeeps UKB regs r.
  Proof.
    intros regs c a n R10 R11 R14 R12 Hc Ha Han Hn.
    destruct (Z.lt_ge_cases n 8) as [Hs | Hb].
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_crc32_z + 0x6e0)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepz F_crc32_z_x580 D_crc32_z_x580.
          stepb_tk F_crc32_z_x584 D_crc32_z_x584 ltac:(zcond).
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & K1).
      destruct (tailBu_run r1 c a n S10 S11 S14 S12 Hc Ha Han Hn) as (r2 & M2 & T14 & K2).
      exists r2. split; [exact M2|]. split; [exact T14 | solve_kb].
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_crc32_z + 0x594)) : word) m rom)
               (fun r => getr r 10 = Z_to_bv 64 CTAB /\ getr r 11 = Z_to_bv 64 a /\ getr r 14 = Z_to_bv 64 c
                         /\ getr r 12 = Z_to_bv 64 n /\ getr r 13 = Z_to_bv 64 (-1) /\ getr r 15 = Z_to_bv 64 (-2)
                         /\ getr r 16 = Z_to_bv 64 7 /\ lkeeps UKB regs r)).
      { eexists. split.
        - stepz F_crc32_z_x580 D_crc32_z_x580.
          stepb_ft F_crc32_z_x584 D_crc32_z_x584 ltac:(zcond).
          stepz F_crc32_z_x588 D_crc32_z_x588. stepz F_crc32_z_x58c D_crc32_z_x58c. stepz F_crc32_z_x590 D_crc32_z_x590.
          apply mst_refl.
        - post. }
      cbv beta. intros r1 (S10 & S11 & S14 & S12 & S13 & S15 & S16 & K1).
      set (q := Z.to_nat (n / 8)).
      assert (Hq : 8 * Z.of_nat q <= n < 8 * Z.of_nat q + 8).
      { subst q. rewrite Z2Nat.id by (apply Z.div_pos; lia).
        pose proof (Z.div_mod n 8 ltac:(lia)). pose proof (Z.mod_pos_bound n 8 ltac:(lia)). lia. }
      destruct (t8u_loop q r1 c a n S10 S11 S14 S12 S13 S15 S16 Hc Ha Han
                  ltac:(subst q; pose proof (Z.div_le_lower_bound n 8 1 ltac:(lia) ltac:(lia)); lia) Hq)
        as (r2 & M2 & T10 & T11 & T12 & T14 & K2).
      destruct (tailBu_run r2 _ (a + 8 * Z.of_nat q) (n - 8 * Z.of_nat q) T10 T11 T14 T12 ltac:(crc_rng) ltac:(lia) ltac:(lia) ltac:(lia))
        as (r3 & M3 & U14 & K3).
      exists r3. split; [eapply msteps_trans; [exact M2 | exact M3]|]. split; [|solve_kb].
      rewrite U14. replace (Z.to_nat n) with (8 * q + Z.to_nat (n - 8 * Z.of_nat q))%nat by lia.
      rewrite bl_app, crc_bytes_app. replace (Z.of_nat (8 * q)) with (8 * Z.of_nat q) by lia. reflexivity.
  Qed.
End CRCA.
End FXG.
