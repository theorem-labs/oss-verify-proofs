(* SPDX-License-Identifier: MIT *)

(* zlib 1.4 Section: 1.4's gzfwrite
   (0x896b0) has a 48-byte frame, so [Hstk_w] / [Hstk_rt] say 48, not 16; and it first
   clears the error stall with gz_error(state, Z_OK, NULL) (jal at 0x89750; the one at 0x8977c is the size_t
   message, which the statement's [size * nitems < 2 ^ 31] rules out), so the Section takes gz_error's contract as
   PGzclose_wB does ([Hpc_e], [Hstk_e], [Hfk_e], [Hcr_e], gz_error's live chunks in [Hlvw], [HERR]) and the errno
   pair of GzWriteContractsB's ERRNO_IV form ([Hclkeep], [Hcl_errno]).  r3's gzfwrite_stmtA pays
   [cr_of FGz_error] on top of [cr_byteso]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** size * nitems as mul and mulhu see it, for a request below 2^31 ([mul_land_c2w] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC2W/PGzFwrite.v). *)

(** The same as the A-lineage stepper writes mul's operands. *)
Lemma mul_modA : forall a b, 0 <= a -> 0 <= b -> a * b < 2 ^ 31 ->
  a mod 18446744073709551616 * (b mod 18446744073709551616) = a * b.
Proof.
  intros a b Ha Hb Hab. change 18446744073709551616 with (2 ^ 64).
  destruct (Z.eq_dec b 0) as [E|N].
  - subst. rewrite Z.mod_0_l by lia. lia.
  - destruct (Z.eq_dec a 0) as [Ea|Na]; [subst; rewrite Z.mod_0_l by lia; lia|].
    assert (a < 2 ^ 31) by nia. assert (b < 2 ^ 31) by nia.
    rewrite (Z.mod_small a), (Z.mod_small b) by lia. reflexivity.
Qed.

(** divu on two words below 2^64, the divisor not 0 ([divu_c2w] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC2W/PGzFwrite.v). *)
Lemma divuA : forall a b, 0 <= a < 2 ^ 64 -> 0 < b < 2 ^ 64 ->
  mul_div M_DIVU (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a / b).
Proof.
  intros a b Ha Hb.
  change (mul_div M_DIVU (Z_to_bv 64 a) (Z_to_bv 64 b))
    with (if bv_unsigned (Z_to_bv 64 b) =? 0 then Z_to_bv 64 (-1) else bv_divu (Z_to_bv 64 a) (Z_to_bv 64 b)).
  rewrite (unsigned_lit b) by lia. replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  assert (Hq : 0 <= a / b < 2 ^ 64).
  { split; [apply Z.div_pos; lia|]. apply Z.le_lt_trans with a; [apply Z.div_le_upper_bound; nia | lia]. }
  apply bv_eq. rewrite bv_divu_unsigned. rewrite (unsigned_lit a), (unsigned_lit b), (unsigned_lit (a / b)) by lia.
  first [reflexivity | apply bv_wrap_small; change (bv_modulus 64) with (2 ^ 64); lia].
Qed.


(** The head's 16 pad bytes are all there (the cells are well formed), so the word at +76 is [again]. *)
Lemma pad_len_wf : forall have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                          reset skip seek err msg (pad0 pad1 : list byte),
  cells_wf (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                    reset skip seek err msg pad0 pad1) -> (16 <= length pad0)%nat.
Proof.
  intros. unfold gz_head in H. cbn [cells_wf cell_wf] in H.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  cbn in *. rewrite ?length_firstn, ?length_skipn in *. lia.
Qed.

Lemma skip8_gen : forall (A X Z Y : list byte), length Z = 4%nat -> (16 <= length A + length X + 4 + length Y)%nat ->
  (length A <= 4)%nat -> (length X <= 4)%nat -> (length Y <= 4)%nat ->
  firstn 4 (skipn 8 (A ++ X ++ Z ++ Y)) = Z.
Proof.
  intros A X Z Y HZ H HA HX HY.
  assert (LA : length A = 4%nat) by lia. assert (LX : length X = 4%nat) by lia.
  rewrite app_assoc.
  assert (E8 : 8%nat = length (A ++ X)) by (rewrite length_app; lia).
  rewrite E8, skipn_app, skipn_all, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite <- HZ. apply firstn_app_exact.
Qed.

Lemma again_word : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (pad0 : list byte), (16 <= length (pad0_14 g pad0))%nat ->
  firstn 4 (skipn 8 (pad0_14 g pad0)) = le4 (wz (g_again g)).
Proof.
  intros ptr DS IS g pad0 H. unfold pad0_14 in *. rewrite !length_app, length_le4 in H.
  apply skip8_gen; [apply length_le4| | rewrite length_firstn; lia | | rewrite length_firstn; lia].
  - lia.
  - destruct (g_mode g =? GZ_READ); [rewrite length_le4; lia| rewrite length_firstn; lia].
Qed.

Section Gzfwrite.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzfwrite = 0x98d80.
Hypothesis Hpcw : pc_of FGz_write = 0x9880c.
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hstk_w : 48 + stack_of FGz_write <= stack_of FGzfwrite.
Hypothesis Hstk_e : 48 + stack_of FGz_error <= stack_of FGzfwrite.
Hypothesis Hstk_rt : 48 + RT_STACK <= stack_of FGzfwrite.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Halign : law_owned_align addr env.  (* B (UBSan): the handle alignment arm, as PGzinitB / PGzcompB and the U walks *)
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hfkw : (fk_of FGz_write <= fk_of FGzfwrite)%nat.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzfwrite)%nat.
Hypothesis Hlvw : (lv_of FGz_write + lv_of FGz_error <= lv_of FGzfwrite)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
(** The credit terms' parameters (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hwrite : gz_write_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    as PGzclose_wB). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzfwrite's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]), for a request of [k] bytes. *)
(** fix (B): the result [g2] of a write handle [g] is a write handle (the post [HA]'s res_api, its gz_step), so the
    API's refund [cr_backo (Some g2)] is the callee's [cr_back g2]. *)
Local Ltac fw_backo_write HA g g2 Hm :=
  let msq := fresh "msq" in let Hpq := fresh "Hpq" in let Hrq := fresh "Hrq" in let Hst := fresh "Hst" in
  let Em := fresh "Em" in
  destruct (asta_eq _ _ _ _ _ HA) as (msq & (Hpq & _) & _);
  destruct Hpq as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hrq);
  destruct Hrq as ((_ & _ & Hst & _) & _);
  destruct Hst as [_ Hst];
  destruct (Hst g g2 eq_refl eq_refl) as (Em & _);
  rewrite Hm in Em;
  erewrite cr_backo_write by exact Em.

(** errno's cell across a call with no client writes (as PGzclose_wB). *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hfk_e Hfkw Hlvw fk_of lv_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Definition fw_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (k file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               ERRNO_IV [] (fun r0 : option G * Z => owned (fst r0))
               (fun r0 s0' m0' a0' => res_api f k file r0 s0' m0' a0' /\ sz_keep f (fst r0) /\ errno_cellA m0') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue (ra, s0..s3 back, the frame popped, the return) at 0x897a8 (after the 0 returns' li, or after
    divu and the j), at runtime state [Σ'] from memory [m2], whose frame cells are the entry's. *)
Lemma fw_exit : forall (f : option G) (k file : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 x2 x3 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -48)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp [] ->
  rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -48) ->
  res_api f k file r s2' m2 a0 -> sz_keep f (fst r) -> errno_cellA m2 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (fw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f k file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x98e70) fc None m2 (seg_rom bsegs)).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of Hlaws client.
  intros f k file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 x2 x3 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc junk Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk HR Hszk Herr2 Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _ & _ & _ & Lmono & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 48) with 48 in Hsfr. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs48; lia| rewrite Hs48; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Lmono c s s2' m m2 sp sp [] ERRNO_IV Hfr (Z.le_refl _) (fun _ _ => I))|].
    split; [apply keeps_nil| exact (conj KR (conj Hszk Herr2))].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -48) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

Lemma fw_exit_e : forall (f : option G) (k file : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 x2 x3 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -48)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -48) ->
  res_api f k file r s2' m2 a0 -> sz_keep f (fst r) -> errno_cellA m2 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (fw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f k file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x98e70) fc None m2 (seg_rom bsegs)).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of Hlaws client.
  intros f k file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 x2 x3 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc junk Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk HR Hszk Herr2 Hfc Hlo Hsp63.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _ & _ & _ & Lmono & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 48) with 48 in Hsfr. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs48; lia| rewrite Hs48; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|].
    split; [apply keeps_nil| exact (conj KR (conj Hszk Herr2))].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -48) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

Definition fw_at (s : St) (m m1 : mem) (c : Cl) (lo : Z) (Σ : rts RT) (sp tp ra s0 s1 s2 s3 : word) (f : option G)
    (file Bf : Z) (bs : list Z) : Prop :=
  env c s m1 (owned f) (wz (bv_unsigned sp + -48)) tp lo
  /\ frame c s s m m1 sp [] /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ ART RT Σ m1
  /\ stk bsegs m1 lo (bv_unsigned sp + -48)
  /\ (exists junk : list byte, rw_cells bsegs m1 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
  /\ gzf s m1 file f /\ bytes_at bsegs m1 Bf (gz_bytes bs)
  /\ munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1.

(** The 0 returns before the call: NULL, a non-writing handle or a stalled error. *)
Lemma gzfwrite_wexit : forall (f : option G) (file Bf size nitems : Z) (bs : list Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  0 <= size -> 0 <= nitems -> size * nitems < 2 ^ 31 -> zlen bs = size * nitems ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m (wz file) ->
  lo <= bv_unsigned sp - stack_of FGzfwrite -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> not_writing g = true) -> errno_cellA m ->
  evt bsegs (fw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f (size * nitems) file (f, 0) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) (wz size) (wz nitems) (wz file) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc 0x98d80 m).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of AF Hzri Hzrd Hlaws Halign client Hstk_rt Hclkeep Hcl_errno.
  intros f file Bf size nitems bs ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Hs Hn Hsn Hlb (Henv & Htp & Hlive & Hcl & Hcf & Hbd) [Hf _] Hlo Hsp Hfc HART Hcall Hapi Hex Herrm.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, Kenv, KART.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end).
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned f)) m m0).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m0 (owned f) sp (wz (bv_unsigned sp + -48)) tp lo Kenv ltac:(rewrite Esp; lia) MUo WM
                ltac:(assumption)) as Henv1.
  destruct (Lown c s m m0 (owned f) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  pose proof (errno_frame _ _ _ _ _ _ Hfr0 Herrm) as Herr0.
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL: 0 *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. if_lit. zstep.
    eapply (fw_exit None (size * nitems) 0 (None, 0) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia) | idtac].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]| split; [cbn [snd]; lia| split; [apply gz_step_same; lia|]]].
    intros g E; discriminate E. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m0 _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 76) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 76) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
  rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb3 : 0 <= (addr (g_self g) + 76) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  specialize (Hex g eq_refl).
  assert (Hres : forall k s2', 0 <= k -> s2' = s -> res_api (Some g) k (addr (g_self g)) (Some g, 0) s2' m0 (wz 0)).
  { intros k s2' Hk0' ->. split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|].
    split; [cbn [snd]; lia|]. split; [apply gz_step_same; lia| exact Hapi]. }
  (* beqz a3 *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a4,a3,7; bnez a4 (0x98de0), the trap arm closed by UTrap *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Kenv) as Hal16.
  zstep. zstep. ubr Kal.
  (* the shadow base, then the check on mode passes *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  { (* not writing: 0 *)
    zstep.
    eapply (fw_exit (Some g) (size * nitems) (addr (g_self g)) (Some g, 0) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia)
               | (apply Hres; [lia| reflexivity]) | idtac]. }
  (* the check on err *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  { (* no error: not_writing is false *)
    exfalso.
    assert (Hmw : g_mode g = GZ_WRITE).
    { try (change 18446744073709551615 with (Z.ones 64) in K2; rewrite Z.land_ones in K2 by lia).
      unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K2); lia. }
    assert (Hew : g_err g = Z_OK).
    { unfold Z_OK. apply (mod64_int_eq_l _ _ K4); lia. }
    unfold not_writing in Hex. rewrite Hmw, Hew in Hex. discriminate Hex. }
  (* an error: the stall check *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep.
  assert (Hpl : (16 <= length (pad0_14 g pad0))%nat) by (eapply pad_len_wf; exact (proj1 (proj1 Hhead))).
  rewrite (again_word g pad0 Hpl), sext_extract_le4, sx32_wz by (unfold in_int in *; lia).
  zstep. brf K6.
  { (* stalled? no: again = 0, return 0 *)
    zstep.
    eapply (fw_exit (Some g) (size * nitems) (addr (g_self g)) (Some g, 0) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia)
               | (apply Hres; [lia| reflexivity]) | idtac]. }
  exfalso.
  assert (Hmw : g_mode g = GZ_WRITE).
  { try (change 18446744073709551615 with (Z.ones 64) in K2; rewrite Z.land_ones in K2 by lia).
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K2); lia. }
  assert (Ha0 : g_again g <> 0) by (intro E; apply K6; rewrite E; reflexivity).
  unfold not_writing in Hex. rewrite Hmw, Z.eqb_refl, (proj2 (Z.eqb_neq _ _) Ha0) in Hex.
  rewrite andb_false_r in Hex. discriminate Hex.
  Unshelve. all: (match goal with |- Z => exact 0 | |- _ => idtac end).
Qed.

(** At gz_error's entry (jal at 0x89750): the machine state, and [fw_at]. *)
Definition fw_e1 (g : G) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (Bf size nitems : Z) (bs : list Z) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (x4 x5 x6 : word),
    ms = entry_st (wz 0x98e2c) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g))) (wz Bf)
           (wz (addr (g_self g))) (wz 0) (wz 0) (wz (addr (g_self g))) x4 x5 x6 a7 (wz size) (wz nitems)
           s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x88d4c m1
    /\ fw_at s m m1 c lo Σ sp tp ra s0 s1 s2 s3 (Some g) (addr (g_self g)) Bf bs.

(** From gzfwrite's entry to gz_error's, for a writing handle (no error, or a stalled one). *)
Lemma gzfwrite_e1 : forall (g : G) (file Bf size nitems : Z) (bs : list Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g) file s m (wz file) ->
  bytes_at bsegs m Bf (gz_bytes bs) -> bv_unsigned sp <= Bf ->
  lo <= bv_unsigned sp - stack_of FGzfwrite -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) ->
  not_writing g = false ->
  evt bsegs (fw_e1 g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
               Bf size nitems bs)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) (wz size) (wz nitems) (wz file) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc 0x98d80 m).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of AF Hzri Hzrd Hlaws Halign client Hstk_rt.
  intros g file Bf size nitems bs ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ (Henv & Htp & Hlive & Hcl & Hcf & Hbd) [Hf _] HBy HBsp Hlo Hsp Hfc HART Hcall Hapi Hnw.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ HBy) as KBy. clear HBy.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, KBy, Kenv, KART.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end).
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m0).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m0 (owned (Some g)) sp (wz (bv_unsigned sp + -48)) tp lo Kenv ltac:(rewrite Esp; lia) MUo
                WM ltac:(assumption)) as Henv1.
  destruct (Lown c s m m0 (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr0].
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  assert (HBy0 : bytes_at bsegs m0 Bf (gz_bytes bs)).
  { eapply bytes_at_transport; [exact KBy| exact MU|]. cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m0 _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 76) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 76) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
  rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb3 : 0 <= (addr (g_self g) + 76) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [H1 _]. apply negb_false_iff in H1.
    apply Z.eqb_eq in H1. exact H1. }
  assert (Hea : g_err g = Z_OK \/ g_again g <> 0).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [_ H2]. apply andb_false_iff in H2.
    destruct H2 as [H2|H2]; [left; apply negb_false_iff, Z.eqb_eq in H2; exact H2
                            | right; apply Z.eqb_neq in H2; exact H2]. }
  (* beqz a3 *)
  zstep. br K.
  (* B (UBSan): the handle alignment check, and a4,a3,7; bnez a4 (0x98de0), the trap arm closed by UTrap *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Kenv) as Hal16.
  zstep. zstep. ubr Kal.
  (* the shadow base, the check on mode, mode = GZ_WRITE *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. rewrite Hmw. first [if_lit | br K2].
  (* the check on err *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  - (* err = 0: on to the call *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact Henv1|]. split; [exact Hfr0|]. split; [exact WM|]. split; [assumption|].
    split; [exact HART0|]. split; [exact Hstk0|]. split; [eexists; exact FR|]. split; [exact Hf0|]. split; [exact HBy0| exact MU].
  - (* an error: stalled, so again <> 0 *)
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep.
    assert (Hpl : (16 <= length (pad0_14 g pad0))%nat) by (eapply pad_len_wf; exact (proj1 (proj1 Hhead))).
    rewrite (again_word g pad0 Hpl), sext_extract_le4, sx32_wz by (unfold in_int in *; lia).
    zstep. brf K6.
    { exfalso. destruct Hea as [He|Ha].
      - apply K4. rewrite He. reflexivity.
      - apply Ha. apply (mod64_int_eq_l _ _ K6); unfold in_int in *; lia. }
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact Henv1|]. split; [exact Hfr0|]. split; [exact WM|]. split; [assumption|].
    split; [exact HART0|]. split; [exact Hstk0|]. split; [eexists; exact FR|]. split; [exact Hf0|]. split; [exact HBy0| exact MU].
  Unshelve. all: (match goal with |- Z => exact 0 | |- _ => idtac end).
Qed.

(** From gz_error's return (0x89754) to gz_write's entry: no overflow (mulhu), a request that is not empty, then
    gz_write(state, buf, size * nitems) with s0 now the size (registers only). *)
Lemma gzfwrite_w1b : forall (A Bf size nitems : Z)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m1 : mem),
  0 < size -> 0 < nitems -> size * nitems < 2 ^ 31 ->
  evt bsegs (fun ms => exists x2, ms = entry_st (wz 0x98e60) sp gp tp t0 t1 t2 (wz A) (wz Bf) (wz A) (wz Bf) x2 a3 a4
                  a5 a6 a7 (wz size) (wz nitems) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x9880c m1
                  /\ x2 = wz (size * nitems))
    (entry_st ra sp gp tp t0 t1 t2 (wz A) (wz Bf) a0 a1 a2 a3 a4 a5 a6 a7 (wz size) (wz nitems) s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc 0x98e2c m1).
Proof.
  intros A Bf size nitems ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
         Hs Hn Hsn.
  assert (Hsz : size < 2 ^ 31) by (nia). assert (Hnz : nitems < 2 ^ 31) by (nia).
  assert (Hpos : 0 < size * nitems) by (nia).
  assert (Hml : size mod 18446744073709551616 * (nitems mod 18446744073709551616) = size * nitems)
    by (apply mul_modA; lia).
  unfold entry_st.
  (* B: mulhu a2,s2,s3 (A: mv a0,s3; mv a1,s2; beqz s2; mulhu a2,a1,a0; snez a2,a2) *)
  zstep.
  assert (Hmh : (size mod 18446744073709551616 * (nitems mod 18446744073709551616)) ≫ 64 = 0).
  { rewrite Hml, Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
  assert (Hmh2 : (size * nitems) ≫ 64 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
  try first [rewrite Hmh | rewrite Hmh2].
  zstep. first [if_lit | br K6].
  zstep. try rewrite Hml. zstep. clear Hml Hmh Hmh2.
  brf K7; [exfalso; first [lia | (revert K7; rewrite Z.mod_small by lia; lia) | (let T := type of K7 in idtac "K7" T; fail)]|].
  (* B: mv a0,s0; mv a1,s1; jal gz_write (A had mv s0,a1 between: B keeps size in s2, s0 stays the state) *)
  zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  try (reflexivity).
Qed.

(** gz_write's post, as its [call_contract_A] gives it back at gzfwrite's call. *)
Definition fw_wpost (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (Bf len : Z) (r : G * Z) (s' : St)
    (sp gp tp size s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x98e60) (wz (bv_unsigned sp + -48)) gp tp size s1 s2 s3
               s4 s5 s6 s7 s8 s9 s10 s11 c s m1 lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0)))
               (fun r0 s0' m0' a0' => GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                                        (addr (g_self g)) r0 s0' m0' a0'
                                      /\ w_back g (fst r0) /\ gz_used (fst r0) <= gz_used g + len
                                      /\ (snd r0 = 0 \/ snd r0 = len) /\ g_direct (fst r0) = g_direct g
                                      /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                                      /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                                          s_ain (g_strm (fst r0)) <> 0 -> in_off (fst r0) = 0)
                                      /\ sz_keep (Some g) (Some (fst r0)) /\ errno_cellA m0')
               r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 (ms_mem ms').

(** From gz_write's return to gzfwrite's: the number of whole items written (divu), then the epilogue. *)
Lemma gzfwrite_w2 : forall (g g1 : G) (size nitems : Z) (r : G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x2 x3 : word) (m m1 : mem) (c : Cl) (s s1' s' : St) (lo : Z)
    (junk : list byte) ms,
  0 < size -> 0 <= nitems -> size * nitems < 2 ^ 31 -> size * nitems <> 0 ->
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  frame c s s1' m m1 sp [] ->
  rw_cells bsegs m1 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  api_ok (Some g1) -> g_mode g1 = GZ_WRITE -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> gz_used g1 = gz_used g ->
  x_pos (g_x g1) = x_pos (g_x g) -> addr (g_self g1) = addr (g_self g) -> sz_keep (Some g) (Some g1) ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  errno_cellA m -> (forall x : Z, bv_unsigned sp + -48 <= x -> outside ERRNO_IV x) ->
  fw_wpost g1 s1' m1 c lo Σ' 0 (size * nitems) r s' sp gp tp x1 x2 (wz size) x3 s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  evt bsegs (fw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (size * nitems)
               (addr (g_self g)) (Some (fst r), snd r / size) s') ms.
Proof using Hlvw Hfkw Hfk_e lv_of fk_of Hlaws client Hclkeep Hcl_errno.
  intros g g1 size nitems [g2 r2] Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x1 x2 x3 m m1 c s s1' s' lo junk
         ms Hs Hn Hsn Hnz Henv Htp Hfr1 FR Hapi Hmw Emd1 Efd1 Eu1 Ex1 Eself Hszk1 Hlo Hsp63 Herrm Hout_e [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48).
  { apply unsigned_lit. pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _). lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs16 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
  destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr01 & Hdir2 & Hxp2 & Hflat2 & Hszk2 & Herr2w).
  cbn [fst snd] in *.
  replace (ret_pc (wz 0x98e60)) with (wz 0x98e60) by (apply bv_eq; vm_compute; reflexivity).
  rewrite gzw_wz in He0. subst b0.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs16; lia|].
    apply Hout_e. cbn [cells_size csize Nat.add Z.of_nat] in Hx. lia. }
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))
             (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H))). }
  assert (Hr2 : 0 <= r2 <= size * nitems) by (destruct Hr01 as [E|E]; rewrite E; lia).
  assert (Hq1 : 0 <= r2 / size) by (apply Z.div_pos; lia).
  assert (Hq2 : r2 / size <= r2).
  { apply Z.div_le_upper_bound; [lia|]. assert (r2 * 1 <= r2 * size) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
  (* divu a0,a0,s0 *)
  assert (Hn1 : 1 <= nitems) by (destruct (Z.eq_dec nitems 0) as [E|N]; [subst; lia| lia]).
  assert (Hsz : size < 2 ^ 31).
  { assert (size * 1 <= size * nitems) by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
  pose proof Herr2w as Herr2.
  (* B (UBSan): beqz s2 to the trap (size = 0), then divu a0,a0,s2 (A: divu a0,a0,s0) *)
  zstep. ubr Kd.
  zstep. rewrite divuA by lia. zstep.
  rewrite <- Eself.
  eapply (fw_exit_e (Some g) (size * nitems) (addr (g_self g1)) (Some g2, r2 / size) Σ').
  all: first [eassumption | right; reflexivity | lia | exact (sz_keep_trans _ _ _ Hszk1 Hszk2) | idtac].
  destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2). destruct (Hapi g1 eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (_ & Hroom0 & Hsi0 & _ & _ & _ & Hsw0). destruct (Hsr2 Hsrc Hroom0) as [Hsrc2 Hroom2].
  split; [split; [rewrite gzw_wz; reflexivity | exact Hf2]|].
  split; [cbn [snd]; lia|].
  split.
  { split; [intros E; discriminate|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
    pose proof (proj1 (proj2 Hf2 g2 eq_refl)) as Hk2. unfold gz_ok in Hk2.
    split; [rewrite Emd2; exact Emd1|]. split; [rewrite Efd2; exact Efd1|]. lia. }
  destruct (Hwa Hmw) as (_ & _ & _ & _ & _ & Hflat & _).
  apply api_of_wA; [rewrite Emd2; exact Hmw | exact Hfresh2 | exact Hmsg2 | exact Hout2 | exact Hsrc2 | exact Hroom2
                   | exact (Hflat2 Hflat) | exact (Hsi2 Hsi0) | exact (Hsw2 Hsw0)].
Qed.

(** The empty-request walk to the epilogue: decide each literal branch, step otherwise, and stop at 0x897a8
    (never stepping past it). *)
Local Ltac z0_fin Hml :=
  first [ (apply evt_done; do 2 eexists; reflexivity)
        | (if_lit; z0_fin Hml)
        | (progress (try rewrite Hml; rewrite ?Z.mul_0_r, ?Z.mul_0_l, ?Z.shiftr_0_l, ?Z.mod_0_l by lia); z0_fin Hml)
        | (lazymatch goal with
           | |- evt _ _ (MS _ _ (Z_to_bv 64 626288) _ _ _ _) => fail
           | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
           end; zstep; z0_fin Hml) ].

(** From gz_error's return (0x89754) to the epilogue (0x897a8) for an empty request: no overflow, the product 0,
    then 0 in a0 (registers only). *)
Lemma gzfwrite_z0 : forall (A Bf size nitems : Z)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m1 : mem),
  0 <= size -> 0 <= nitems -> size * nitems < 2 ^ 31 -> size * nitems = 0 ->
  evt bsegs (fun ms => exists x1 x2, ms = MS (mkR ra sp gp tp t0 t1 t2 (wz A) (wz Bf) (wz 0) x1 x2 a3 a4 a5 a6 a7
                  (wz size) (wz nitems) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x98e70) fc None m1 (seg_rom bsegs))
    (entry_st ra sp gp tp t0 t1 t2 (wz A) (wz Bf) a0 a1 a2 a3 a4 a5 a6 a7 (wz size) (wz nitems) s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc 0x98e2c m1).
Proof.
  intros A Bf size nitems ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1
         Hs Hn Hsn Hz.
  assert (Hml : size mod 18446744073709551616 * (nitems mod 18446744073709551616) = size * nitems)
    by (apply mul_modA; lia).
  (* B: no beqz s2 before the mulhu (A had one), so each case is one straight walk to the epilogue *)
  destruct (Z.eq_dec size 0) as [E0|N0].
  - subst size. unfold entry_st. z0_fin Hml.
  - assert (Hn0 : nitems = 0) by nia. subst nitems. unfold entry_st. z0_fin Hml.
Qed.

(** gz_error's [Orest] at gzfwrite's call (the handle's blocks but the state block and the message), and its length
    against HERR's bound: at most 3 blocks besides the stream's. *)
Definition fw_orest (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma fw_orest_len : forall g, (length (z_allocs dblocks iblocks g) <= 6)%nat -> (length (fw_orest g) <= 9)%nat.
Proof.
  intros g H. unfold fw_orest. rewrite length_app. cbn [length]. unfold buf_allocs.
  destruct (g_size g =? 0); [cbn [length]; lia|].
  destruct (b_ptr (g_in g)), (b_ptr (g_out g)); cbn [length app]; lia.
Qed.

Lemma fw_orest_perm : forall g, Permutation (owned (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ fw_orest g).
Proof.
  intros g. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, fw_orest, msg_allocs. apply perm_skip.
  destruct (g_msg g) as [[p bs0]|]; [|reflexivity]. cbn [app].
  lazymatch goal with |- Permutation (?B ++ ?P :: ?q :: ?Z) (?q :: ?B ++ ?P :: ?Z) =>
    change (B ++ P :: q :: Z) with (B ++ [P] ++ q :: Z); change (B ++ P :: Z) with (B ++ [P] ++ Z);
    rewrite !app_assoc; apply Permutation_sym, Permutation_middle end.
Qed.

(** gz_error's [Orest] lies outside the state block (gzf_rel's disjointness; GzCompKitB's [fp_self_sep]). *)
Lemma fw_orest_sep : forall g, ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr (fw_orest g)).
Proof.
  intros g Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map] in Hd.
  destruct Hd as [Hd _]. rewrite Forall_forall in Hd |- *. intros iv Hin. apply Hd.
  unfold fp_of in Hin. apply in_map_iff in Hin as (x & Ex & Hx). subst iv.
  assert (Hx' : In x (gz_owned dblocks iblocks g)).
  { unfold fw_orest in Hx. unfold gz_owned. rewrite in_app_iff in Hx |- *. cbn [In] in Hx |- *.
    rewrite in_app_iff. tauto. }
  exact (in_map (fun pn : ptr * Z => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Hx').
Qed.

(** gz_error(state, Z_OK, NULL)'s result on a write handle (no message after it) is a gz_state again: its head
    from gz_error's post, the rest kept ([K] of HERR). *)
Lemma fw_disj_app : forall l1 l2,
  ivs_disjoint (l1 ++ l2) <->
  ivs_disjoint l1 /\ ivs_disjoint l2 /\ Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a) l2) l1.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn [app ivs_disjoint].
  - split; [intros H; split; [exact I| split; [exact H| constructor]]| intros (_ & H & _); exact H].
  - split.
    + intros [Ha H]. apply Forall_app in Ha. destruct Ha as [Ha1 Ha2]. apply IH in H. destruct H as (H1 & H2 & H3).
      split; [split; assumption|]. split; [exact H2|]. constructor; assumption.
    + intros ((Ha1 & H1) & H2 & H3). apply Forall_cons_iff in H3. destruct H3 as [Ha2 H3].
      split; [apply Forall_app; split; assumption|]. apply IH. split; [exact H1| split; assumption].
Qed.

Lemma fw_fp_split : forall (g : G),
  gz_fp addr dblocks iblocks g
  = fp_of addr ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
    ++ (fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g)).
Proof.
  intros g. unfold gz_fp, gz_allocs, gz_owned, msg_allocs, fp_of.
  destruct (g_msg g) as [[p bs]|]; cbn [map app]; rewrite !map_app; cbn [map app]; rewrite <- !app_assoc; reflexivity.
Qed.

Lemma fw_rel_err : forall m m' (g : G) h' e' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2,
  g_mode g = GZ_WRITE -> (exists off, s_src (g_strm g) = SrcIn off) ->
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps bsegs ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (fw_orest g)) m m' ->
  rw_cells bsegs m' (addr (g_self g))
    (head_cells addr (set_msg None (set_err e' (set_have h' g))) nxt inp outp start skip how eof past rst pad0 pad1) ->
  gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g))
    (set_msg None (set_err e' (set_have h' g))).
Proof using Hzrd Hzri Hfk_e Hfkw Hlvw fk_of lv_of.
  intros m m' g h' e' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hmw [off Esrc] Hzs Hf Hmem Hz Hdisj Hrng Hk Hhead'.
  set (A := addr (g_self g)) in *.
  assert (HK : forall p n, In (p, n) (fw_orest g) -> 0 <= n -> agree_on m m' (addr p) n).
  { intros p n Hin Hn. eapply keeps_agree_iv; [exact Hk| right; exact (in_map _ _ _ Hin)| cbn [fst snd]; lia
                                              | cbn [fst snd]; lia]. }
  pose proof (fw_fp_split g) as Efp.
  pose proof (fw_fp_split (set_msg None (set_err e' (set_have h' g)))) as Efp'.
  change (gz_fp addr dblocks iblocks (set_msg None (set_err e' (set_have h' g)))
          = fp_of addr ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
            ++ ([] ++ fp_of addr (z_allocs dblocks iblocks g))) in Efp'.
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply fw_disj_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply fw_disj_app in Drest. destruct Drest as (_ & Ddbl & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rdbl].
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split.
  { apply (rw_cells_agree bsegs m m' _ _ Hzs). eapply keeps_agree_iv; [exact Hk| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split; [intros Hol _; apply Hf3; [exact Hol| intros Hr; exfalso; rewrite Hmw in Hr; unfold GZ_WRITE, GZ_READ in Hr;
                                       discriminate]|].
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg).
    pose proof Hf as (Hfi & Hfo & _).
    split.
    { intros Hsz. destruct (Hfi Hsz) as (pi & Epi & ->). apply (u8arr_agree bsegs m m' _ _ (Hin Hsz)).
      unfold gz_bytes. rewrite length_map. apply HK; [| unfold zlen; lia].
      unfold fw_orest. apply Z.eqb_neq in Hsz. rewrite Hsz. apply in_or_app. left. apply in_or_app. left.
      unfold buf_allocs. rewrite Epi. left. reflexivity. }
    split.
    { intros Hol. destruct (Hfo Hol) as (po & Epo & ->). apply (u8arr_agree bsegs m m' _ _ (Hou Hol)).
      unfold gz_bytes. rewrite length_map. apply HK; [| unfold zlen; lia].
      destruct Hol as [Hsz _]. unfold fw_orest. apply Z.eqb_neq in Hsz. rewrite Hsz. apply in_or_app. left.
      apply in_or_app. right. unfold buf_allocs. rewrite Epo. left. reflexivity. }
    split.
    { intros Ha. specialize (Huser Ha). revert Huser. cbn [set_msg set_err set_have set_x g_strm]. rewrite Esrc.
      exact (fun H => H). }
    split.
    { apply (u8arr_agree bsegs m m' _ _ Hpath).
      unfold gz_bytes. rewrite length_map, length_app. cbn [length].
      replace (Z.of_nat (length (snd (g_path g)) + 1)) with (zlen (snd (g_path g)) + 1) by (unfold zlen; lia).
      apply HK; [| unfold zlen; lia]. unfold fw_orest. apply in_or_app. right. left. reflexivity. }
    intros p bs Em. discriminate Em. }
  split.
  { unfold gz_zstate in Hz |- *. cbn [set_msg set_err set_have set_x g_strm].
    change (gz_live (set_msg None (set_err e' (set_have h' g)))) with (gz_live g).
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ez.
    { destruct Hz as [j Hj]. exists j. apply (rw_cells_agree bsegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact Hk| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia. }
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzrd _ m m' _ d Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fw_orest, fp_of. rewrite map_app. apply in_or_app. right. cbn [map]. right.
        unfold z_allocs. rewrite Ez. exact Hiv.
    - destruct Hz as (Hzr & Eti & Eto). split; [| split; assumption].
      apply (Hzri m m' _ i Hzr). eapply keeps_sub; [exact Hk|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (A + GZ_OFF_STRM, A + GZ_STATE_SIZE). split; [left; reflexivity|]. cbn [fst snd].
        unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia].
        right. unfold fw_orest, fp_of. rewrite map_app. apply in_or_app. right. cbn [map]. right.
        unfold z_allocs. rewrite Ez. exact Hiv.
    }
  rewrite Efp'.
  split.
  - apply fw_disj_app. split; [exact Dpre|]. split; [exact Ddbl|].
    eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha).
  - apply Forall_app. split; [exact Rpre| exact Rdbl].
Qed.

Lemma fw_gz_ok_err : forall (g : G) h e, gz_ok g -> (e = Z_OK \/ e = Z_MEM_ERROR) -> (h = 0 \/ h = x_have (g_x g)) ->
  gz_ok (set_msg None (set_err e (set_have h g))).
Proof.
  intros g h e Hk He Hh. unfold gz_ok in Hk |- *.
  cbn [set_msg set_err set_have set_x g_x g_err x_have x_next x_pos g_mode g_fd g_size g_want g_direct g_how g_start
       g_eof g_past g_level g_strategy g_reset g_skip g_seek g_strm g_in g_out g_path g_again].
  assert (Hh' : 0 <= h < 2 ^ 31) by (destruct Hh as [-> | ->]; lia).
  assert (He' : in_int e) by (destruct He as [-> | ->]; unfold in_int, Z_OK, Z_MEM_ERROR; lia).
  clear Hh He.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  unfold in_int in *.
  repeat split; try assumption; try lia.
Qed.

Lemma gzfwrite_okA_of : (forall g : G, (length (z_allocs dblocks iblocks g) <= 6)%nat) -> (forall d, 0 <= phi d) ->
  law_wr_frame frame wr_ok ->
  gzfwrite_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hwrite HPHI0 HKC HC Hcri Hlvw Hfkw Hnobs AF Hzri Hzrd Hlaws Halign client Hstk_rt Hstk_w Hpcw Hpc gbind_mbind gret_mret Hpc_e Hstk_e Hfk_e Hcr_e HERR Hclkeep Hcl_errno Hphi.
  intros Hzb Hphi0 Hwrf. unfold gzfwrite_stmtA, call_contract_Ar. intros f file Bf size nitems bs Hs Hn Hsn Hlb Hroom Hapi Hszf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (HBy & HF & Ha0 & Ha1 & Ha2 & Hat & Hwok & HBsp & HB0 & HBhi & Herrm) HBs Hlo Hsp Hfc
         Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  subst a0 a1 a2. destruct Hat as [Hf Ha3]. subst a3.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  unfold gzfwrite.
  assert (Hexit : (forall g, f = Some g -> not_writing g = true) ->
                  implMA bsegs node nstep obsF (gret gops (f, 0)) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (fw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f
                            (size * nitems) file r s') cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ
                       /\ rt_credit RT Σ - (cr_byteso C KC phi PHI0 (cr_of FGz_init) f (size * nitems) + cr_of FGz_error)
                          + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzfwrite)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned (fst r))) cf).
  { intros Hx. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (fw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f (size * nitems) file (f, 0) s)
             cf Hms HAp).
    - intros ms <-. exact (gzfwrite_wexit f file Bf size nitems bs ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5
                             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Hs Hn Hsn Hlb Henv (conj Hf eq_refl) Hlo
                             Hsp Hfc HART Hcall Hapi Hx Herrm).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity|]].
      split; [cbn [fst]; pose proof (cr_backo_le C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) f (size * nitems) Hcri
                                      ltac:(lia)); lia|].
      split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  destruct (not_writing g) eqn:Hnw; [apply Hexit; intros g' E; inversion E; subst g'; exact Hnw|].
  assert (Hmw : g_mode g = GZ_WRITE).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [H1 _]. apply negb_false_iff in H1.
    apply Z.eqb_eq in H1. exact H1. }
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  (* gzfwrite's entry to gz_error's (jal at 0x89750) *)
  rewrite gbind_mbind.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (fw_e1 g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              Bf size nitems bs) cf Hms HAp).
  - intros ms <-. exact (gzfwrite_e1 g (addr (g_self g)) Bf size nitems bs ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2
                           s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv
                           (conj Hf eq_refl) HBy HBsp Hlo Hsp Hfc HART Hcall Hapi Hnw).
  - intros ms' c' (m1 & x4 & x5 & x6 & -> & Henv1 & Hfr1 & WM1 & Hmi1 & HART1 & Hstk1 & FR1 & Hf1 & HBy1 & MU1) HA1.
    destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
    destruct (Hwa Hmw) as (Hfresh & Hroom0 & Hsrc0 & Hmsg & Hout & _).
    pose proof (fw_orest_perm g) as HOperm.
    assert (HOin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (fw_orest g))
      by (unfold fw_orest; apply in_or_app; right; left; reflexivity).
    pose proof (proj1 (Hapi g eq_refl)) as _.
    pose proof Hf1 as [[_ Hrel1] _].
    destruct Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    assert (HhdE : rw_cells bsegs m1 (addr (g_self g))
                     (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)) by exact Hhead.
    pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
    pose proof Hrng as Hrng'. unfold gz_fp, gz_allocs, fp_of in Hrng'. cbn [map] in Hrng'.
    apply Forall_cons_iff in Hrng' as [[HS0 HS1] Hrng'].
    cbn [fst snd] in HS0, HS1.
    assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
    { intros p bq Em. rewrite Forall_forall in Hrng'.
      assert (Hin : In (addr p, addr p + (zlen bq + 1))
                       (map (fun pn : ptr * Z => (addr (fst pn), addr (fst pn) + snd pn)) (gz_owned dblocks iblocks g))).
      { apply (in_map (fun pn : ptr * Z => (addr (fst pn), addr (fst pn) + snd pn)) _ (p, zlen bq + 1)).
        unfold gz_owned. rewrite Em. rewrite in_app_iff. right. right. apply in_or_app. left. left. reflexivity. }
      pose proof (Hrng' _ Hin) as [Hq1 Hq2]. cbn [fst snd] in Hq1, Hq2.
      assert (0 <= zlen bq) by (unfold zlen; lia). lia. }
    pose proof (fun Hl => HERR g Z_OK None 0 (fw_orest g) nxt inp outp start skip how eof past rst pad0 pad1
                  ltac:(unfold in_int, Z_OK; lia) ltac:(assumption) HS0 ltac:(lia)
                  ltac:(assumption) HOin Hl (fw_orest_sep g Hdisj) Hmsg Hmr) as HE.
    assert (HpE : GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))).
    { destruct Hmem as (_ & _ & _ & [Hpb _] & _). split; [exact Hpb| assumption]. }
    assert (HcallE : call_ok RT Σ m1 (wz (bv_unsigned sp + -48)) lo).
    { split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK in *; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    assert (HloE : lo <= bv_unsigned (wz (bv_unsigned sp + -48)) - stack_of FGz_error) by (rewrite Esp; lia).
    assert (HspE : bv_unsigned (wz (bv_unsigned sp + -48)) mod 16 = 0).
    { rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    (* gz_error's env: the owned list in HERR's order (law_perm) *)
    pose proof Hlaws as (_ & _ & _ & Lperm & _).
    assert (HenvE : env_A addr env cl_live cl_frames RT Σ c s m1 ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ fw_orest g)
                      (wz (bv_unsigned sp + -48)) tp lo).
    { split; [exact (Lperm _ _ _ _ _ _ _ _ HOperm Henv1)|]. split; [exact Htp|].
      split; [exact (Permutation_Forall HOperm Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length HOperm). exact Hbd. }
    pose proof (fw_orest_len g (Hzb g)) as HOlen.
    pose proof (HE HOlen) as HE1. cbv zeta in HE1. rewrite Hpc_e in HE1.
    assert (HcrE : cr_of FGz_error <= rt_credit RT Σ).
    { pose proof (cr_byteso_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g (size * nitems) Hcri
                    ltac:(lia) ltac:(lia)). lia. }
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    16: exact HA1.
    { exact HE1. }
    { exact HenvE. }
    { split; [exact HhdE|]. split; [exact HpE|]. split; [reflexivity|].
      split; [rewrite gzw_wz; reflexivity| reflexivity]. }
    { constructor. }
    { exact HloE. }
    { exact HspE. }
    { exact Hfc. }
    { exact (pin_fdfs_only PMc (cfg_model cf) Hfd). }
    { exact (pin_mat_stable PMc (cfg_model cf) Hms). }
    { exact HART1. }
    { exact HcallE. }
    { rewrite Esp. lia. }
    { lia. }
    { exact HcrE. }
    { lia. }
    intros g' st1 cf1 (Σ1 & HAs1 & Hfr1' & Hcr1' & Hsp01' & Hvs1' & Hlv1' & Hlk1').
    (* gz_error's result: no message, have and err maybe changed, the rest of the handle g's *)
    destruct (asta_eq RT Σ1 _ _ cf1 HAs1) as (ms1 & [Hp1 Haft1] & HAe1).
    destruct Hp1 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & m2 &
                     -> & Hfc2 & HenvA2 & Hfr2 & Hkp2 & HR2).
    destruct HR2 as (Her & Hmok2 & Hnone & Hhead2 & _).
    pose proof Her as (h' & e' & msg' & Eg' & He' & Hh').
    pose proof (Hnone eq_refl) as En. subst g'. cbn [g_msg set_msg] in En. subst msg'.
    assert (EOr : fw_orest (set_msg None (set_err e' (set_have h' g))) = fw_orest g) by reflexivity.
    assert (HOp2 : Permutation ((g_self g, GZ_STATE_SIZE) :: msg_allocs (set_msg None (set_err e' (set_have h' g)))
                                ++ fw_orest g) (owned (Some (set_msg None (set_err e' (set_have h' g)))))).
    { rewrite <- EOr. apply Permutation_sym. exact (fw_orest_perm _). }
    set (g' := set_msg None (set_err e' (set_have h' g))) in *.
    assert (Hrel2 : gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m2 (addr (g_self g)) g').
    { cbv zeta in Hkp2. exact (fw_rel_err m1 m2 g h' e' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1
                                 p1 p2 Hmw Hsrc0 Hzs Hfields Hmem Hz Hdisj Hrng Hkp2 Hhead2). }
    assert (Hgok2 : gz_ok g').
    { exact (fw_gz_ok_err g h' e' Hgok He' Hh'). }
    assert (Hf2 : gzf st1 m2 (addr (g_self g)) (Some g')).
    { split; [split; [reflexivity| exact Hrel2]|]. intros g0 E0. injection E0 as <-. split; [exact Hgok2| lia]. }
    assert (Hlen : (nitems * size) mod 2 ^ 64 = size * nitems) by (rewrite Z.mul_comm; apply Z.mod_small; lia).
    assert (Hovf : negb (size =? 0) && negb ((nitems * size) mod 2 ^ 64 / size =? nitems) = false).
    { rewrite Hlen. destruct (Z.eq_dec size 0) as [E|N]; [subst; reflexivity|].
      replace (negb (size =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact N).
      rewrite Z.mul_comm, Z.div_mul by exact N. rewrite Z.eqb_refl. reflexivity. }
    cbv beta zeta. rewrite Hovf, Hlen.
    assert (Hapi' : api_ok (Some g')).
    { destruct (Hwa Hmw) as (Hfr_ & Hrm_ & Hsi_ & Hms_ & Hou_ & Hfl_ & Hsw_).
      apply api_of_wA; [exact Hmw | exact Hfr_ | intros _; reflexivity | exact Hou_ | exact Hsrc | exact Hrm_
                       | exact Hfl_ | exact Hsi_ | exact Hsw_]. }
    assert (Hszk' : sz_keep (Some g) (Some g')).
    { apply sz_keep_of; [reflexivity | intros _; reflexivity | intros E; left; exact E | cbn; lia]. }
    destruct (size * nitems =? 0) eqn:Ez.
    { apply Z.eqb_eq in Ez. rewrite gret_mret.
      pose proof Hlaws as (_ & Lstkz & _ & _ & _ & _ & _ & _ & _ & Ltransz & Lmonoz & Labovez & _).
      pose proof (Lstkz _ _ _ _ _ _ _ Henv0) as (Hlo0z & _ & _).
      assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
      destruct HenvA2 as (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2).
      destruct Haft1 as (HART2 & Hmi2 & Hstk2). rewrite Hs16 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
      destruct FR1 as [junk FR1].
      assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). intros x Hx. eapply Labovez; [exact Hfr2| rewrite Hs16; lia| exact I]. }
      assert (Hfr12 : frame c s st1 m m2 sp []).
      { exact (Ltransz _ _ _ _ _ _ _ _ _ Hfr1 (Lmonoz _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H))). }
      pose proof (errno_frame _ _ _ _ _ _ Hfr12 Herrm) as Herr2.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
               (fw_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (size * nitems)
                  (addr (g_self g)) (Some g', 0) st1) cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAe1)).
      - intros ms Hmsz. subst ms.
        replace (ret_pc (wz 626220)) with (wz 626220) by (apply bv_eq; vm_compute; reflexivity).
        eapply evt_cut; [eapply gzfwrite_z0; lia|].
        intros ms' (x1' & x2' & ->).
        eapply (fw_exit (Some g) (size * nitems) (addr (g_self g)) (Some g', 0) Σ1).
        all: first [eassumption | lia | idtac].
        { split; [split; [cbn [snd]; first [rewrite gzw_wz; reflexivity | reflexivity] | exact Hf2]|].
          split; [cbn [snd]; lia|].
          split.
          { split; [intros E; discriminate|]. intros g1 g1' E1 E2. injection E1 as <-. injection E2 as <-.
            unfold g'. change (gz_used (set_msg None (set_err e' (set_have h' g)))) with (gz_used g).
            change (x_pos (g_x (set_msg None (set_err e' (set_have h' g))))) with (x_pos (g_x g)).
            split; [reflexivity|]. split; [reflexivity|]. split; lia. }
          cbn [fst]. destruct (Hwa Hmw) as (Hfr_ & Hrm_ & Hsi_ & Hms_ & Hou_ & Hfl_ & Hsw_).
          apply api_of_wA; [exact Hmw | exact Hfr_ | intros _; reflexivity | exact Hou_ | exact Hsrc | exact Hrm_
                           | exact Hfl_ | exact Hsi_ | exact Hsw_]. }
      - intros c'' H. destruct (asta_unpin RT Σ1 (fun _ => True) (cfg_model cf1) _ c'' H) as [HA' _].
        exists Σ1. split; [exact HA'| split; [exact Hfr1'|]].
        assert (Ebk : cr_backo C KC phi (Some g') = cr_backo C KC phi (Some g)) by reflexivity.
        pose proof (cr_backo_le C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) (Some g) (size * nitems) Hcri
                      ltac:(lia)).
        cbn [fst]. rewrite Ebk. 
        split; [lia| split; [exact Hsp01'| split; [exact Hvs1'| split; [lia|]]]].
        eapply live_keep_perm_r; [exact HOp2|]. eapply live_keep_perm_l; [exact HOperm| exact Hlk1']. }
    apply Z.eqb_neq in Ez.
    assert (Hs0 : 0 < size) by (assert (size <> 0) by (intros E; apply Ez; rewrite E; lia); lia).
    assert (Hn0 : 0 < nitems) by (assert (nitems <> 0) by (intros E; apply Ez; rewrite E; lia); lia).
    pose proof Hlaws as (_ & Lstkw & _ & _ & _ & _ & _ & _ & _ & Ltransw & Lmonow & Labovew & _).
    assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    pose proof HenvA2 as (Henv2 & Htp2 & Hlive2 & Hcl2 & Hcf2 & Hbd2).
    pose proof Haft1 as (HART2 & Hmi2 & Hstk2). rewrite Hs16 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
    destruct FR1 as [junk FR1].
    assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). intros x Hx. eapply Labovew; [exact Hfr2| rewrite Hs16; lia| exact I]. }
    assert (Hfr12 : frame c s st1 m m2 sp []).
    { exact (Ltransw _ _ _ _ _ _ _ _ _ Hfr1 (Lmonow _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H))). }
    pose proof (errno_frame _ _ _ _ _ _ Hfr12 Herrm) as Herr2.
    assert (HBlen : Z.of_nat (length (gz_bytes bs)) = size * nitems).
    { unfold gz_bytes. rewrite length_map. rewrite <- Hlb. reflexivity. }
    assert (HBy2 : bytes_at bsegs m2 Bf (gz_bytes bs)).
    { eapply bytes_at_agree; [exact HBy1|]. intros x Hx. rewrite HBlen in Hx.
      first [ (symmetry; eapply Labovew; [exact Hfr2| | exact I]; rewrite Hs16; unfold wa;
               rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64);
               rewrite Z.mod_small by lia; lia)
            | (eapply Labovew; [exact Hfr2| | exact I]; rewrite Hs16; lia)
            | (symmetry; eapply Labovew; [exact Hfr2| | exact I]; rewrite Hs16; lia) ]. }
    rewrite gbind_mbind.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _ _ cf1 mat_stable_true
              (asta_pin RT Σ1 _ _ cf1 HAe1)).
    { intros ms Hmsz. subst ms.
      replace (ret_pc (wz 626220)) with (wz 626220) by (apply bv_eq; vm_compute; reflexivity).
      eapply gzfwrite_w1b; lia. }
    intros msw cw (x2 & -> & ->) HA2.
    destruct (Hapi' g' eq_refl) as (Hsrc' & Hwa' & _).
    destruct (Hwa' Hmw) as (Hfresh' & Hroom' & Hsi' & Hmsg' & Hout' & Hflat' & Hsw').
    assert (Hskq : g_skip g' <> 0 -> g_seek g' <> 0).
    { intros Hk. change (g_skip g <> 0) in Hk. change (g_seek g <> 0).
      destruct Hgok as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Hsq&_). rewrite Hsq.
      destruct (g_skip g =? 0) eqn:E; [apply Z.eqb_eq in E; contradiction| discriminate]. }
    assert (EB : cr_bytesa C KC phi PHI0 (cr_of FGz_init) g' (size * nitems)
                 = cr_byteso C KC phi PHI0 (cr_of FGz_init) (Some g) (size * nitems)).
    { rewrite (cr_byteso_write _ _ _ _ _ g _ Hmw). reflexivity. }
    pose proof (Hwrite g' (addr (g_self g)) Bf (size * nitems) bs) as HW.
    rewrite Hpcw in HW.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply HW; [lia | exact Hlb | exact HF | exact Hmw | intros g0 E0; injection E0 as <-; exact (Hroom g eq_refl)
                | exact Hfresh' | exact Hmsg' | exact Hout' | exact Hsrc' | exact Hroom' | exact (Hszk' Hszf)
                | exact Hskq].
    + split; [exact (Lperm _ _ _ _ _ _ _ _ HOp2 Henv2)|]. split; [exact Htp2|].
      split; [exact (Permutation_Forall HOp2 Hlive2)|]. split; [exact Hcl2|]. split; [exact Hcf2|].
      rewrite <- (Permutation_length HOp2). exact Hbd2.
    + split; [split; [exact Hf2| reflexivity]|]. split; [exact HBy2|]. split; [reflexivity|]. split; [reflexivity|].
      split; [left; rewrite Hs16; lia|].
      split; [exact (Hwrf _ _ _ _ _ _ _ _ Hfr12 (Hwok g eq_refl Hmw))|].
      split; [exact HB0|]. split; [lia| exact Herr2].
    + exact (bs_stack_after RT AF Σ Σ1 m1 m2 (bv_unsigned sp) [(Bf, size * nitems)] HART1 HART2 Hsp01' Hvs1'
               ltac:(unfold RT_STACK in *; lia) ltac:(constructor; [exact HBsp| constructor])
               (bs_push RT AF Σ m m1 (bv_unsigned sp + -48) (bv_unsigned sp) _ HART MU1
                  ltac:(unfold RT_STACK in *; lia) HBs)).
    + rewrite Hs16. lia.
    + rewrite Hs16. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc2.
    + exact (pin_fdfs_only (fun _ => True) (cfg_model cf1) fdfs_only_true).
    + exact (pin_mat_stable (fun _ => True) (cfg_model cf1) mat_stable_true).
    + exact HART2.
    + split; [rewrite Hs16; exact Hstk2|]. split; [rewrite Hsp01'; exact Hsp0|].
      split; [rewrite Hs16; unfold RT_STACK in *; lia|].
      split; [rewrite Hs16; lia|]. rewrite Hs16. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Hs16. unfold rt_ceil in *. rewrite Hvs1'. lia.
    + rewrite Hfr1'. lia.
    + rewrite EB. lia.
    + lia.
    + exact HA2.
    + intros [g2 r2] s' cf' (Σ' & HA3 & Hfr' & Hcr' & Hsp0' & Hvsh' & Hlv' & Hlk'). cbv beta iota.
      rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
               (fw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (size * nitems)
                  (addr (g_self g)) (Some g2, r2 / size) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA3)).
      * intros ms3 Hms3.
        exact (gzfwrite_w2 g g' size nitems (g2, r2) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _
                 m m2 c s st1 s' lo junk ms3 Hs0 Hn Hsn Ez Henv0 Htp Hfr12 FR2 Hapi' Hmw eq_refl eq_refl eq_refl eq_refl
                 eq_refl Hszk' ltac:(lia) Hsp63 Herrm
                 ltac:(intros xe Hxe; pose proof (af_sp0_range RT AF Σ m HART) as Hr0;
                       unfold ERRNO_IV, TP_A, SEGTOP_A, STACK_WIN, RT_STACK in *; cbn [outside]; split; [lia| exact I])
                 Hms3).
      * intros c'' H. destruct (asta_unpin RT Σ' (fun _ => True) (cfg_model cf') _ c'' H) as [HA' _].
        exists Σ'. split; [exact HA'| split; [rewrite Hfr'; exact Hfr1'|]].
        split.
        { cbn [fst]. fw_backo_write HA' g g2 Hmw. rewrite EB in Hcr'. cbv beta in Hcr'. cbn [fst] in Hcr'. lia. }
        split; [rewrite Hsp0'; exact Hsp01'|]. split; [rewrite Hvsh'; exact Hvs1'|]. split; [lia|].
        eapply live_keep_perm_l; [exact HOperm|]. eapply live_keep_trans; [exact Hlk1'|].
        eapply live_keep_perm_l; [exact HOp2| exact Hlk'].
Qed.

Theorem gzfwrite_okA : gzfwrite_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hwrite HPHI0 HKC HC Hcri Hlvw Hfkw Hnobs AF Hzri Hzrd Hlaws Halign client Hstk_rt Hstk_w Hpcw Hpc gbind_mbind gret_mret Hpc_e Hstk_e Hfk_e Hcr_e HERR Hclkeep Hcl_errno Hdblen Hphi Hwr_frame Hiblen.
  apply gzfwrite_okA_of; [intros g| exact Hphi| exact Hwr_frame].
  unfold z_allocs. destruct (s_z (g_strm g)); [cbn; lia | exact (Hdblen _) | exact (Hiblen _)].
Qed.

End Gzfwrite.
