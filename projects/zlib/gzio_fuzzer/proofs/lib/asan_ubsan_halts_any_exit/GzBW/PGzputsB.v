(* SPDX-License-Identifier: MIT *)

(* zlib 1.4 Section: 1.4's gzputs
   (0x89fd0, frame 48) first clears the error stall with gz_error(state, Z_OK, NULL) (jal at 0x8a068; the one at
   0x8a0bc is the length message, which the statement's [zlen str < 2 ^ 31] rules out), so the Section takes
   gz_error's contract as PGzclose_wB does ([Hpc_e], [Hstk_e], [Hfk_e], [Hcr_e], gz_error's live chunks in [Hlvw],
   [HERR]) and the errno pair of GzWriteContractsB's ERRNO_IV form ([Hclkeep], [Hcl_errno]).  r3's gzputs_stmtA
   pays [cr_of FGz_error] on top of [cr_byteso]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB GzWriteCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** [lor_ones64_c2w] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzC2W/PGzPuts.v. *)
Lemma lor_ones64A : forall x, 0 <= x < 2 ^ 64 -> Z.lor (Z.ones 64) x = Z.ones 64.
Proof.
  intros x Hx. apply Z.bits_inj'. intros n Hn. rewrite Z.lor_spec.
  destruct (Z_lt_le_dec n 64) as [Hl|Hh].
  - rewrite Z.ones_spec_low by lia. reflexivity.
  - rewrite Z.ones_spec_high by lia. cbn [orb].
    destruct (Z.eq_dec x 0) as [E|N]; [subst; apply Z.testbit_0_l|].
    apply Z.bits_above_log2; [lia|]. apply (proj1 (Z.log2_lt_pow2 x n ltac:(lia))).
    apply Z.lt_le_trans with (2 ^ 64); [lia | apply Z.pow_le_mono_r; lia].
Qed.

(** gzputs's result as sltu / neg / or leave it on the ASan image: -1 for a short write, else the length
    (the plain model's result). *)
Lemma puts_retA : forall r len, 0 <= len < 2 ^ 31 -> (r = 0 \/ r = len) ->
  wz (Z.lor ((0 + - Z.b2z (r <? len)) mod 18446744073709551616) len) = wz (if r <? len then -1 else len).
Proof.
  intros r len Hl Hr. destruct (Z.ltb_spec r len) as [H|H]; cbn [Z.b2z].
  - change ((0 + - 1) mod 18446744073709551616) with (Z.ones 64). rewrite lor_ones64A by lia.
    apply Z_to_bv_eqm. change (Z.ones 64) with (2 ^ 64 - 1). rewrite (Z.mod_small (2 ^ 64 - 1)) by lia.
    apply Z.mod_unique with (-1); lia.
  - change ((0 + - 0) mod 18446744073709551616) with 0. rewrite Z.lor_0_l. reflexivity.
Qed.

(** 1.4: [again] (+76) is the third run of [pad0_14]. *)
Lemma pad0_againA : forall {ptr DS IS : Type} (g : gzst ptr DS IS) p, (16 <= length p)%nat ->
  firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g)).
Proof.
  intros ptr DS IS g p L.
  assert (LA : length (firstn 4 p) = 4%nat) by (rewrite length_firstn; lia).
  assert (LB : length (firstn 4 (skipn 4 p)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  unfold pad0_14. destruct (g_mode g =? GZ_READ);
    rewrite app_assoc, skipn_app, skipn_all2 by (rewrite length_app, ?length_le4, ?LA, ?LB; lia);
    rewrite length_app, ?length_le4, ?LA, ?LB; cbn [Nat.add Nat.sub skipn app];
    rewrite firstn_app, length_le4, firstn_all2 by (rewrite length_le4; lia);
    rewrite Nat.sub_diag, firstn_O, app_nil_r; reflexivity.
Qed.

(** 1.4's result (snez / seqz / and / neg / or): -1 for a nonempty string none of which was written, else what was. *)
Lemma puts_ret14A : forall r len, 0 <= len < 2 ^ 31 -> 0 <= r <= len ->
  wz (Z.lor ((0 + - Z.land (Z.b2z (0 <? len)) (Z.b2z (r <? 1))) mod 18446744073709551616) r)
  = wz (if negb (len =? 0) && (r =? 0) then -1 else r).
Proof.
  intros r len Hl Hr.
  destruct (Z.ltb_spec 0 len); destruct (Z.ltb_spec r 1); destruct (Z.eqb_spec len 0); destruct (Z.eqb_spec r 0);
    try lia; cbn [Z.b2z negb andb].
  all: first [ (change (Z.land 1 1) with 1; change ((0 + - 1) mod 18446744073709551616) with (Z.ones 64);
                rewrite lor_ones64A by lia; apply Z_to_bv_eqm; change (Z.ones 64) with (2 ^ 64 - 1);
                rewrite (Z.mod_small (2 ^ 64 - 1)) by lia; apply Z.mod_unique with (-1); lia)
             | (first [change (Z.land 1 0) with 0 | change (Z.land 0 1) with 0 | change (Z.land 0 0) with 0];
                change ((0 + - 0) mod 18446744073709551616) with 0; rewrite Z.lor_0_l; reflexivity) ].
Qed.

Section Gzputs.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGzputs = 0x99768.
Hypothesis Hpcw : pc_of FGz_write = 0x9880c.
Hypothesis Hpcs : cpc_of CStrlen = 0x47384.
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hstk_s : 48 + cstack_of CStrlen <= stack_of FGzputs.
Hypothesis Hstk_w : 48 + stack_of FGz_write <= stack_of FGzputs.
Hypothesis Hstk_e : 48 + stack_of FGz_error <= stack_of FGzputs.
Hypothesis Hstk_rt : 48 + RT_STACK <= stack_of FGzputs.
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
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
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
Hypothesis Hfkw : (fk_of FGz_write <= fk_of FGzputs)%nat.
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzputs)%nat.
Hypothesis Hlvw : (lv_of FGz_write + lv_of FGz_error <= lv_of FGzputs)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hcr_e : 0 <= cr_of FGz_error.
(** The credit terms' parameters (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.
Hypothesis Hstrlen : strlen_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hwrite : gz_write_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
(** HERR's [Orest] (the blocks besides the
    state and its message: the path, in, out and the deflate side's) numbers at most 9, so the deflate side's
    blocks are bounded (5 at the instance's dblocksA; as PGzungetcOkB's [Hiblen] for the inflate side). *)
Hypothesis Hdblen : forall d, (length (dblocks d) <= 6)%nat.
Hypothesis Hiblen : forall i, (length (iblocks i) <= 6)%nat.  (* gz_error's HERR needs length Orest <= 9 also on a writing handle whose stream is ZInf; producer GzApiInstW r3m (IRealS.iblocks has at most 2 blocks) *)
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    as PGzclose_wB). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzputs's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]), for a string of [k] bytes. *)
(** fix (B): the result [g2] of a write handle [g] is a write handle (the post [HA]'s res_api, its gz_step), so the
    API's refund [cr_backo (Some g2)] is the callee's [cr_back g2]. *)
Local Ltac ps_backo_write HA g g2 Hm :=
  let msq := fresh "msq" in let Hpq := fresh "Hpq" in let Hrq := fresh "Hrq" in let Hst := fresh "Hst" in
  let Em := fresh "Em" in
  destruct (asta_eq _ _ _ _ _ HA) as (msq & (Hpq & _) & _);
  destruct Hpq as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Hrq);
  destruct Hrq as ((_ & _ & Hst & _) & _);
  destruct Hst as [_ Hst];
  destruct (Hst g g2 eq_refl eq_refl) as (Em & _);
  rewrite Hm in Em;
  erewrite cr_backo_write by exact Em.

Definition ps_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (k file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 c s m lo ERRNO_IV [] (fun r0 : option G * Z => owned (fst r0))
               (fun r0 s0' m0' a0' => res_api f k file r0 s0' m0' a0' /\ sz_keep f (fst r0) /\ errno_cellA m0') r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** errno's cell across a call that writes none of the caller's memory (PGzclose_wB's). *)
Lemma errno_frameP : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Cl Hcl_errno Hclkeep Hfk_e Hfkw Hlvw St client fk_of frame lv_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

(** The epilogue at 0x89ac0 (sext.w of the result in s3; ra, s0..s3 back; the frame popped; the return), at runtime
    state [Σ'] from memory [m2], whose frame cells are the entry's. *)
Lemma ps_exit : forall (f : option G) (k file v : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 x2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  - 2 ^ 31 <= v < 2 ^ 31 -> snd r = v ->
  env c s m (owned f) sp tp lo ->
  env c s2' m2 (owned (fst r)) (wz (bv_unsigned sp + -48)) tp lo -> tp = wz TP_A ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ')) (owned (fst r)) ->
  incl (cl_live c) (rt_live RT Σ') -> incl (cl_frames c) (rt_frames RT Σ') ->
  (length (rt_live RT Σ') <= length (cl_live c) + length (owned (fst r)))%nat ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -48) ->
  res_api f k file r s2' m2 (wz v) -> sz_keep f (fst r) -> errno_cellA m2 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (ps_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f k file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 (wz v) s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x99860) fc None m2 (seg_rom bsegs)).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of Hlaws client Hcl_errno Hclkeep.
  intros f k file v r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 x2 a0
         a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc junk Hv Ev Henv0 Henv2 Htp Hlive Hcl Hcf Hbd Hfr FR HART Hmi Hstk HR Hszk Hec Hfc
         Hlo Hsp63.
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
  zstep. rewrite swrap32_mod64 by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c s2' m2 _ sp _ tp lo s m _ Kenv2 Henv0); [rewrite Hs48; lia| rewrite Hs48; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr|].
    split; [apply keeps_nil| exact (conj KR (conj Hszk Hec))].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -48) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** gzputs's facts at entry, after the frame push: the world at sp - 48, the client framed, the handle carried, the
    string and its slack carried, the runtime and the stack, and the frame cells. *)
Definition ps_at (s : St) (m m1 : mem) (c : Cl) (lo : Z) (Σ : rts RT) (sp tp ra s0 s1 s2 s3 : word) (f : option G)
    (file P : Z) (str : list Z) : Prop :=
  env c s m1 (owned f) (wz (bv_unsigned sp + -48)) tp lo
  /\ frame c s s m m1 sp [] /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ ART RT Σ m1
  /\ stk bsegs m1 lo (bv_unsigned sp + -48)
  /\ (exists junk : list byte,
        rw_cells bsegs m1 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
  /\ gzf s m1 file f /\ GzContracts.cstr bsegs m1 P str /\ str_slackA m1 P str
  /\ munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1.

(** The -1 returns before the call: NULL, a non-writing handle or an error. *)
Lemma gzputs_wexit : forall (f : option G) (file P : Z) (str : list Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  0 <= zlen str ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m (wz file) ->
  lo <= bv_unsigned sp - stack_of FGzputs -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f -> errno_cellA m ->
  (forall g, f = Some g -> not_writing g = true) ->
  evt bsegs (ps_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f (zlen str) file (f, -1) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz file) (wz P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc 0x99768 m).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of AF Hzri Hzrd Hlaws Halign client Hstk_rt Hcl_errno Hclkeep.
  intros f file P str ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Hz (Henv & Htp & Hlive & Hcl & Hcf & Hbd) [Hf _] Hlo Hsp Hfc HART Hcall Hapi Hec Hex.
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
  assert (Hec0 : errno_cellA m0).
  { apply (errno_munch m m0 _ Hec MU WM). pose proof (af_sp0_range RT AF Σ m KART) as Hsp0r.
    pose proof Hcall as (_ & Hsw & _). cbn [disjoint_from]. unfold TP_A, SEGTOP_A, STACK_WIN in *.
    split; [|exact I]. lia. }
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
  pose proof (Lmono c s s m m0 sp sp [] ERRNO_IV Hfr0 ltac:(lia) (fun x _ => I)) as Hfr0E.
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. if_lit.
    eapply (ps_exit None (zlen str) 0 (-1) (None, -1) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia) | reflexivity | idtac].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]| split; [cbn [snd]; lia| split; [apply gz_step_same; lia|]]].
    intros g E; discriminate E. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m0 file g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz' & Hdisj & Hrng).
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
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  specialize (Hex g eq_refl).
  assert (Hres : res_api (Some g) (zlen str) (addr (g_self g)) (Some g, -1) s m0 (wz (-1))).
  { split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|].
    split; [cbn [snd]; lia|]. split; [apply gz_step_same; lia| exact Hapi]. }
  (* li s3,-1; beqz a0 *)
  zstep. zstep. br K.
  (* B (UBSan): the handle alignment check, andi a2,a0,7; bnez a2 (0x997cc), the trap arm closed by UTrap *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Kenv) as Hal16.
  zstep. zstep. ubr Kal.
  (* the shadow base, then the check on mode passes *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  { (* not writing: -1 *)
    eapply (ps_exit (Some g) (zlen str) (addr (g_self g)) (-1) (Some g, -1) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia) | reflexivity | idtac]. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { try (change 18446744073709551615 with (Z.ones 64) in K2; rewrite Z.land_ones in K2 by lia).
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K2); lia. }
  (* the check on err *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. brf K4.
  { (* err = 0: writing with no error, so not_writing is false *)
    exfalso. assert (Hew : g_err g = Z_OK).
    { unfold Z_OK. apply (mod64_int_eq_l _ _ K4); lia. }
    unfold not_writing in Hex. rewrite Hmw, Hew in Hex. discriminate Hex. }
  (* err <> 0: the check on again *)
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 76) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 76) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
  rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
  assert (Hb3 : 0 <= (addr (g_self g) + 76) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K6.
  { (* again = 0: -1 *)
    eapply (ps_exit (Some g) (zlen str) (addr (g_self g)) (-1) (Some g, -1) Σ).
    all: first [eassumption | exact (sz_keep_refl _) | lia | (unfold USTACK_TOP in Htop; lia) | reflexivity | idtac]. }
  (* again <> 0: not_writing is false *)
  exfalso.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  rewrite (pad0_againA g pad0 L16), sext_extract_le4, sx32_wz in K6 by (unfold in_int in *; lia).
  assert (Hag : g_again g <> 0).
  { intros E. rewrite E in K6. apply K6. reflexivity. }
  unfold not_writing in Hex. rewrite Hmw in Hex. cbn in Hex.
  apply Z.eqb_neq in Hag. rewrite Hag in Hex. rewrite andb_false_r in Hex. discriminate Hex.
Unshelve. all: exact 0.
Qed.

(** At strlen's entry: the machine state, and [ps_at]. *)
Definition ps_w1 (g : G) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (P : Z) (str : list Z) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (x3 x4 x19 : word),
    ms = entry_st (wz 0x9980c) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g))) (wz P)
           (wz (addr (g_self g))) (wz 0) (wz 0) x3 x4 a5 a6 a7 s2 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x88d4c m1
    /\ ps_at s m m1 c lo Σ sp tp ra s0 s1 s2 s3 (Some g) (addr (g_self g)) P str.

(** From gzputs's entry to strlen's, for a writing handle with no error. *)
Lemma gzputs_w1 : forall (g : G) (file P : Z) (str : list Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some g) file s m (wz file) ->
  GzContracts.cstr bsegs m P str -> str_slackA m P str -> bv_unsigned sp <= P ->
  lo <= bv_unsigned sp - stack_of FGzputs -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok (Some g) ->
  not_writing g = false ->
  evt bsegs (ps_w1 g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
               P str)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz file) (wz P) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc 0x99768 m).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of AF Hzri Hzrd Hlaws Halign client Hstk_rt Hcl_errno Hclkeep.
  intros g file P str ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ (Henv & Htp & Hlive & Hcl & Hcf & Hbd) [Hf _] HStr HSl HPsp Hlo Hsp Hfc HART Hcall Hapi Hnw.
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
  pose proof (keep_intro _ HStr) as KStr. clear HStr.
  pose proof (keep_intro _ HSl) as KSl. clear HSl.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, KStr, KSl, Kenv, KART.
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
  assert (HStr0 : GzContracts.cstr bsegs m0 P str).
  { destruct KStr as [HB HF]. split; [| exact HF]. eapply bytes_at_transport; [exact HB| exact MU|].
    cbn [disjoint_from]. split; [lia| exact I]. }
  assert (HSl0 : str_slackA m0 P str).
  { destruct KSl as (sl & HB & H8). exists sl. split; [| exact H8]. eapply bytes_at_transport; [exact HB| exact MU|].
    cbn [disjoint_from]. unfold zlen. split; [lia| exact I]. }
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
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [H1 _]. apply negb_false_iff in H1.
    apply Z.eqb_eq in H1. exact H1. }
  (* li s3,-1; beqz a0 *)
  zstep. zstep. br K.
  (* B (UBSan): the handle alignment check, andi a2,a0,7; bnez a2 (0x997cc), the trap arm closed by UTrap *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Kenv) as Hal16.
  zstep. zstep. ubr Kal.
  (* the shadow base, the check on mode, mode = GZ_WRITE *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. rewrite Hmw. first [if_lit | br K2].
  (* the check on err *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. try rewrite sx32_wz by lia.
  zstep. brf K4.
  2:{ (* err <> 0: the check on again *)
    pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 76) Hacc ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 76) 8 ltac:(lia)); lia) ltac:(lia)) as SH3.
    pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3.
    rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
    assert (Hb3 : 0 <= (addr (g_self g) + 76) ≫ 3 < 2 ^ 60).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
      apply Z.div_lt_upper_bound; lia. }
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zstep. try rewrite sx32_wz by lia.
    zstep. brf K6.
    { (* again = 0 with an error: not_writing is true *)
      exfalso.
      assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
      rewrite (pad0_againA g pad0 L16), sext_extract_le4, sx32_wz in K6 by (unfold in_int in *; lia).
      assert (Ea : g_again g = 0) by (apply (mod64_int_eq_l _ _ K6); unfold in_int in *; lia).
      assert (Hne : g_err g <> 0).
      { intros E. rewrite E in K4. apply K4. reflexivity. }
      unfold not_writing, Z_OK in Hnw. rewrite Hmw, Ea in Hnw.
      destruct (Z.eqb_spec (g_err g) 0); [contradiction|]. cbn in Hnw. discriminate Hnw. }
    (* mv s0,a0; mv s1,a1; li a1,0; li a2,0; jal gz_error *)
    zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact Henv1|]. split; [exact Hfr0|]. split; [exact WM|]. split; [assumption|].
    split; [exact HART0|]. split; [exact Hstk0|]. split; [eexists; exact FR|]. split; [exact Hf0|].
    split; [exact HStr0|]. split; [exact HSl0| exact MU]. }
  (* mv s0,a0; mv s1,a1; li a1,0; li a2,0; jal gz_error *)
  zstep. zstep. zstep. zstep. zstep.
  apply evt_done. do 4 eexists. split; [reflexivity|].
  split; [exact Henv1|]. split; [exact Hfr0|]. split; [exact WM|]. split; [assumption|].
  split; [exact HART0|]. split; [exact Hstk0|]. split; [eexists; exact FR|]. split; [exact Hf0|].
  split; [exact HStr0|]. split; [exact HSl0| exact MU].
Unshelve. all: exact 0.
Qed.

(** strlen's post, as its [call_contract_A] gives it back at gzputs's call. *)
Definition ps_spost (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ1 : rts RT) (P : Z) (str : list Z)
    (sp gp tp s1 x19 s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ1) frame (wz 0x99818) (wz (bv_unsigned sp + -48)) gp tp
               (wz (addr (g_self g))) s1 (wz P) x19 s4 s5 s6 s7 s8 s9 s10 s11 c s m1 lo [] (fp_of addr (owned (Some g)))
               (fun _ : Z => owned (Some g)) (fun r _ _ a0' => a0' = wz r) (zlen str) s ms'
             /\ rt_after_f RT Σ1 (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 (ms_mem ms').

(** At gz_write's entry, from strlen's return: the machine state, and what strlen's post gives. *)
Definition ps_w2 (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ1 : rts RT) (P : Z) (str : list Z)
    (sp gp tp x19 s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m3 : mem) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz 0x99834) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g))) (wz (zlen str))
           (wz (addr (g_self g))) (wz P) (wz (zlen str)) a3 a4 a5 a6 a7 (wz P) x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
           t6 F fc 0x9880c m3
    /\ frm0 fc /\ env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) (wz (bv_unsigned sp + -48)) tp lo
    /\ frame c s s m1 m3 (wz (bv_unsigned sp + -48)) [] /\ keeps bsegs (fp_of addr (owned (Some g))) m1 m3
    /\ ART RT Σ1 m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo (bv_unsigned sp + -48).

(** From strlen's return to gz_write's entry: the length below 2^31, so its check falls through. *)
Lemma gzputs_w2 : forall (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ1 : rts RT) (P : Z) (str : list Z)
    (sp gp tp s1 x19 s4 s5 s6 s7 s8 s9 s10 s11 : word) ms,
  zlen str < 2 ^ 31 -> bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  ps_spost g s m1 c lo Σ1 P str sp gp tp s1 x19 s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  evt bsegs (ps_w2 g s m1 c lo Σ1 P str sp gp tp x19 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof using Hlvw Hfkw Hfk_e lv_of fk_of Hcl_errno Hclkeep.
  intros g s m1 c lo Σ1 P str sp gp tp s1 x19 s4 s5 s6 s7 s8 s9 s10 s11 ms Hlen Esp [Hpost Haft].
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 &
                     -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & He0).
  destruct Haft as (HART3 & Hmi3 & Hstk3). rewrite Esp in Hstk3. cbn [ms_mem] in HART3, Hmi3, Hstk3.
  subst b0.
  replace (ret_pc (wz 0x99818)) with (wz 0x99818) by (apply bv_eq; vm_compute; reflexivity).
  assert (Hz : 0 <= zlen str) by (unfold zlen; lia).
  assert (Hsh : (zlen str mod 18446744073709551616) ≫ 31 = 0).
  { rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
  assert (Hsh' : zlen str ≫ 31 = 0).
  { rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
  zstep. zstep. zstep. first [rewrite Hsh | rewrite Hsh' | idtac]. first [if_lit | br K].
  zstep. zstep. zstep. zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr3|]. split; [exact Hkp3|].
  split; [exact HART3|]. split; [exact Hmi3| exact Hstk3].
Qed.

(** gz_write's post, as its [call_contract_A] gives it back at gzputs's call. *)
Definition ps_wpost (g : G) (s : St) (m3 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (P len : Z) (r : G * Z) (s' : St)
    (sp gp tp x19 s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x99834) (wz (bv_unsigned sp + -48)) gp tp
               (wz (addr (g_self g))) (wz len) (wz P) x19 s4 s5 s6 s7 s8 s9 s10 s11 c s m3 lo ERRNO_IV []
               (fun r0 : G * Z => owned (Some (fst r0)))
               (fun r0 s0' m0' a0' => GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                                        (addr (g_self g)) r0 s0' m0' a0'
                                      /\ w_back g (fst r0) /\ gz_used (fst r0) <= gz_used g + len
                                      /\ (snd r0 = 0 \/ snd r0 = len) /\ g_direct (fst r0) = g_direct g
                                      /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                                      /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                                          s_ain (g_strm (fst r0)) <> 0 -> in_off (fst r0) = 0)
                                      /\ sz_keep (Some g) (Some (fst r0)) /\ errno_cellA m0')
               r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -48))) lo m3 (ms_mem ms').

(** From gz_write's return to gzputs's: -1 for a short write, else the length; then the epilogue. *)
Lemma gzputs_w3 : forall (g0 g : G) (P : Z) (str : list Z) (r : G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x19 : word) (m m3 : mem) (c : Cl) (s0' s s' : St) (lo : Z)
    (junk : list byte) ms,
  zlen str < 2 ^ 31 ->
  env c s0' m (owned (Some g0)) sp tp lo -> tp = wz TP_A ->
  frame c s0' s m m3 sp [] ->
  rw_cells bsegs m3 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  api_ok (Some g) -> g_mode g = GZ_WRITE ->
  g_mode g = g_mode g0 -> g_fd g = g_fd g0 -> gz_used g = gz_used g0 -> x_pos (g_x g) = x_pos (g_x g0) ->
  sz_keep (Some g0) (Some g) ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> SEGTOP_A <= lo ->
  ps_wpost g s m3 c lo Σ' P (zlen str) r s' sp gp tp x19 s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  evt bsegs (ps_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s0' m lo (Some g0) (zlen str)
               (addr (g_self g)) (Some (fst r), if negb (zlen str =? 0) && (snd r =? 0) then -1 else snd r) s') ms.
Proof using Hlvw Hfkw Hfk_e lv_of fk_of Hlaws client Hcl_errno Hclkeep.
  intros g0 g P str [g2 r2] Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x19 m m3 c s0' s s' lo junk ms Hlen
         Henv Htp Hfr13 FR Hapi Hmw Em0 Efd0 Eu0 Ex0 Hszk0 Hlo Hsp63 Hseg [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48).
  { apply unsigned_lit. pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _). lia. }
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m4 &
                     -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs48 in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
  destruct HR2 as (((He0 & Hf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Hused2 & Hr01 & Hdir2 & Hxp2 & Hflat2 & Hszk2 & Hec2).
  cbn [fst snd] in *.
  replace (ret_pc (wz 0x99834)) with (wz 0x99834) by (apply bv_eq; vm_compute; reflexivity).
  rewrite gzw_wz in He0. subst b0.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (FR2 : rw_cells bsegs m4 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m3 m4 _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs48; lia|].
    cbn [outside]. split; [unfold TP_A, SEGTOP_A in *; lia| exact I]. }
  assert (Hfr14 : frame c s0' s' m m4 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr13 ltac:(lia) (fun x _ => I))
             (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs48; lia) (fun x H => H))). }
  clear Hfr13 FR.
  assert (Hlz : 0 <= zlen str < 2 ^ 31) by (unfold zlen in *; lia).
  (* sltu a0,a0,s1; neg a0,a0; or s3,a0,s1; j *)
  assert (Hr2 : 0 <= r2 <= zlen str) by (destruct Hr01; lia).
  zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- context [wz (Z.lor ?a ?b)] =>
    replace (wz (Z.lor a b)) with (wz (if negb (zlen str =? 0) && (r2 =? 0) then -1 else r2))
      by (symmetry; apply (puts_ret14A r2 (zlen str) Hlz Hr2))
  end.
  set (v := if negb (zlen str =? 0) && (r2 =? 0) then -1 else r2).
  assert (Hv : - 2 ^ 31 <= v < 2 ^ 31) by (unfold v; destruct (negb (zlen str =? 0) && (r2 =? 0)); lia).
  zstep.
  pose proof (fun H => Hszk2 (Hszk0 H)) as Hszk20.
  eapply (ps_exit (Some g0) (zlen str) (addr (g_self g)) v (Some g2, v) Σ').
  all: first [eassumption | exact (sz_keep_refl _) | lia | reflexivity | idtac].
  destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2). destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  destruct (Hwa Hmw) as (_ & Hroom0 & Hsi0 & _ & _ & Hflat & Hsw0). destruct (Hsr2 Hsrc Hroom0) as [Hsrc2 Hroom2].
  split; [split; [rewrite gzw_wz; reflexivity | exact Hf2]|].
  split; [cbn [snd]; lia|].
  split.
  { split; [intros E; discriminate|]. intros g1 g1' E1 E2. injection E1 as <-. injection E2 as <-.
    pose proof (proj1 (proj2 Hf2 g2 eq_refl)) as Hk2. unfold gz_ok in Hk2.
    split; [rewrite Emd2; exact Em0|]. split; [rewrite Efd2; exact Efd0|]. rewrite <- Eu0, <- Ex0. lia. }
  apply api_of_wA; [rewrite Emd2; exact Hmw | exact Hfresh2 | exact Hmsg2 | exact Hout2 | exact Hsrc2 | exact Hroom2
                   | exact (Hflat2 Hflat) | exact (Hsi2 Hsi0) | exact (Hsw2 Hsw0)].
Qed.

(** 1.4: the gz_error(state, Z_OK, NULL) step.  What gzputs hands gz_error besides the state block and its
    message ([HERR]'s [Orest]): the buffers, the path, the stream's blocks; and the handle gz_error gives back. *)
Definition ps_orest (g : G) : list (ptr * Z) :=
  (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

Lemma ps_owned_perm : forall g : G,
  Permutation (owned (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ ps_orest g).
Proof using Hlvw Hfkw Hfk_e lv_of fk_of.
  intros g. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, ps_orest, msg_allocs.
  apply perm_skip. destruct (g_msg g) as [[p bs]|]; cbn [app]; [|reflexivity].
  set (A := if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g)).
  set (pa := (fst (g_path g), zlen (snd (g_path g)) + 1)). set (Zl := z_allocs dblocks iblocks g).
  symmetry. replace (A ++ pa :: (p, zlen bs + 1) :: Zl) with ((A ++ [pa]) ++ (p, zlen bs + 1) :: Zl)
    by (rewrite <- app_assoc; reflexivity).
  apply Permutation_cons_app. rewrite <- app_assoc. reflexivity.
Qed.

Lemma ps_orest_len : forall g : G, (forall i, s_z (g_strm g) = ZInf i -> (length (iblocks i) <= 6)%nat) ->
  (length (ps_orest g) <= 9)%nat.
Proof using Hdblen Hlvw Hfkw Hfk_e lv_of fk_of.
  intros g Hi. unfold ps_orest, z_allocs, buf_allocs. rewrite length_app. cbn [length].
  destruct (s_z (g_strm g)) eqn:E;
    try match goal with |- context [dblocks ?d] => pose proof (Hdblen d)
                      | |- context [iblocks ?i] => pose proof (Hi i eq_refl) end;
    destruct (g_size g =? 0); cbn [length app]; try rewrite length_app;
    destruct (b_ptr (g_in g)); destruct (b_ptr (g_out g)); cbn [length]; lia.
Qed.

Lemma ps_api_err : forall (g g' : G), api_ok (Some g) -> g_mode g = GZ_WRITE -> err_result g Z_OK g' ->
  g_msg g' = None -> api_ok (Some g').
Proof using Hlvw Hfkw Hfk_e lv_of fk_of.
  intros g g' Ha Hmw (h' & e' & mg' & -> & He & Hh) Hm g1 E. injection E as <-.
  cbn in Hm. subst mg'.
  destruct (Ha g eq_refl) as (Hsrc & Hwr & Her).
  destruct (Hwr Hmw) as (F1 & F2 & F3 & _ & F5 & F6 & F7).
  split; [exact Hsrc|]. split.
  - intros _. split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [intros _; reflexivity|]. split; [exact F5|]. split; [exact F6| exact F7].
  - intros E. cbn in E. rewrite Hmw in E. unfold GZ_WRITE, GZ_READ in E. discriminate E.
Qed.

Lemma ps_sz_err : forall (g g' : G), err_result g Z_OK g' -> sz_keep (Some g) (Some g').
Proof using Hlvw Hfkw Hfk_e lv_of fk_of.
  intros g g' (h' & e' & mg' & -> & _ & _) H g1 E Hm. injection E as <-. exact (H g eq_refl Hm).
Qed.

Lemma ps_cr_err : forall cri n (g g' : G), err_result g Z_OK g' ->
  cr_bytesa C KC phi PHI0 cri g' n = cr_bytesa C KC phi PHI0 cri g n /\ gz_used g' = gz_used g
  /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_direct g' = g_direct g /\ x_pos (g_x g') = x_pos (g_x g)
  /\ g_strm g' = g_strm g /\ g_self g' = g_self g /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g
  /\ in_off g' = in_off g /\ g_size g' = g_size g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_path g' = g_path g /\ g_reset g' = g_reset g /\ g_again g' = g_again g.
Proof using Hlvw Hfkw Hfk_e lv_of fk_of.
  intros cri n g g' (h' & e' & mg' & -> & _ & _). repeat split.
Qed.

Lemma ps_fields_err : forall (g g' : G) inp outp nxt start skip ni no how eof past rst ao,
  g_mode g = GZ_WRITE -> err_result g Z_OK g' ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr g' inp outp nxt start skip ni no how eof past rst ao.
Proof using Hlvw Hfkw Hfk_e lv_of fk_of.
  intros g g' inp outp nxt start skip ni no how eof past rst ao Hmw (h' & e' & mg' & -> & _ & _)
         (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  unfold gz_fields, out_live, comp_live in *. cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size
    g_want g_in g_out g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg
    g_strm g_junk x_have x_next x_pos].
  split; [exact F1|]. split; [exact F2|].
  split; [intros Ho _; apply F3; [exact Ho| rewrite Hmw; unfold GZ_WRITE, GZ_READ; intros E; discriminate E]|].
  split; [exact F4|]. split; [exact F5|]. split; [exact F6|]. split; [exact F7|]. split; [exact F8| exact F9].
Qed.

Lemma ps_gzf_err : forall (g g' : G) (s' : St) (m m' : mem) nxt inp outp start skip ni no ti to how eof past rst ao
    pad0 pad1 p1 p2,
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> g_mode g = GZ_WRITE -> 0 < addr (g_self g) ->
  addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  err_result g Z_OK g' -> g_msg g' = None ->
  keeps bsegs ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (ps_orest g)) m m' ->
  rw_cells bsegs m' (addr (g_self g)) (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1) ->
  gzf s' m' (addr (g_self g)) (Some g').
Proof using Hzrd Hzri Hlvw Hfkw Hfk_e lv_of fk_of C KC phi PHI0.
  intros g g' s' m m' nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hmw Hnz Hhi Her Hm0 Hk Hhead.
  pose proof (ps_cr_err 0 0 g g' Her) as (_ & _ & Emd & _ & Edr & _ & Estrm & Es & _ & _ & _ & Esz & Ein & Eout & Ep
                                          & Ers & _).
  split.
  - split; [exact (f_equal addr (eq_sym Es))|].
    eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m' g g' nxt inp outp
              start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
              (proj1 (Hapi g eq_refl)) Es Ein Eout Ep Estrm Esz Emd Edr).
    + unfold gz_live. rewrite Emd, Ers. reflexivity.
    + left. exact Hm0.
    + destruct Her as (h' & e' & mg' & -> & _ & _). cbn in Hm0. subst mg'. exact Hk.
    + exact Hhead.
    + exact (ps_fields_err g g' inp outp nxt start skip ni no how eof past rst ao Hmw Her Hfields).
  - intros g1 E. injection E as <-. split; [| split; [exact Hnz| exact Hhi]].
    destruct Her as (h' & e' & mg' & -> & He & Hh). pose proof Hgok as Hg'. gz_ok_parts Hg'.
    unfold gz_ok, out_live in *. cbn [set_msg set_err set_have set_x g_self g_x g_mode g_fd g_path g_size g_want
      g_in g_out g_direct g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm
      x_have x_next x_pos].
    unfold in_int in *. destruct He as [He|He]; destruct Hh as [Hh|Hh]; subst e' h'; unfold Z_OK, Z_MEM_ERROR in *;
      repeat split; try lia; try assumption.
Qed.

Lemma ps_envA_perm : forall (Σ : rts RT) c s m O O' sp tp lo, Permutation O O' ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo -> env_A addr env cl_live cl_frames RT Σ c s m O' sp tp lo.
Proof using Hlaws Hlvw Hfkw Hfk_e lv_of fk_of.
  intros Σ c s m O O' sp tp lo HP (He & Ht & Hl & Hc & Hf & Hb).
  pose proof Hlaws as (_ & _ & _ & Lperm & _).
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|]. split; [exact Ht|].
  split; [exact (Permutation_Forall HP Hl)|]. split; [exact Hc|]. split; [exact Hf|].
  rewrite <- (Permutation_length HP). exact Hb.
Qed.

Lemma ps_owned_err : forall (g g' : G), err_result g Z_OK g' -> g_msg g' = None ->
  owned (Some g') = (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ ps_orest g.
Proof using Hlvw Hfkw Hfk_e lv_of fk_of.
  intros g g' (h' & e' & mg' & -> & _ & _) Hm. cbn in Hm. subst mg'. reflexivity.
Qed.

Lemma ps_lk_perm : forall (L L' : list (Z * Z)) (O1 O O' : list (ptr * Z)), Permutation O1 O ->
  live_keep addr L L' O O' -> live_keep addr L L' O1 O'.
Proof using Hlvw Hfkw Hfk_e lv_of fk_of.
  intros L L' O1 O O' HP H p k Hk HL HF. apply H; [exact Hk| exact HL| exact (Permutation_Forall HP HF)].
Qed.

Theorem gzputs_okA : gzputs_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                       env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hwrite Hstrlen HPHI0 Hphi HKC HC Hcri Hlvw Hfkw Hnobs AF Hzri Hzrd Hlaws Halign client Hstk_rt Hstk_w Hstk_s Hpcs Hpcw Hpc cstack_of cpc_of gbind_mbind gret_mret Hpc_e Hstk_e Hfk_e Hcr_e HERR Hclkeep Hcl_errno Hdblen Hwr_frame Hiblen.
  unfold gzputs_stmtA, call_contract_Ar. intros f file P str Hlen Hroom Hapi Hszf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hstr & Ha1 & HPsp & Hwok & Hsl & HP0 & HPhi & Hec) HBs Hlo Hsp Hfc
         Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  subst a1. destruct Hat as [Hf Ha0]. subst a0.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  assert (Hz : 0 <= zlen str) by (unfold zlen; lia).
  unfold gzputs.
  assert (Hexit : (forall g, f = Some g -> not_writing g = true) ->
                  implMA bsegs node nstep obsF (gret gops (f, -1)) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (ps_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f (zlen str) file r s')
                         cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ
                       /\ rt_credit RT Σ - (cr_byteso C KC phi PHI0 (cr_of FGz_init) f (zlen str) + cr_of FGz_error)
                          + cr_backo C KC phi (fst r) <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzputs)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned (fst r))) cf).
  { intros Hx. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (ps_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f (zlen str) file (f, -1) s)
             cf Hms HAp).
    - intros ms <-. exact (gzputs_wexit f file P str ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                             s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Hz Henv (conj Hf eq_refl) Hlo Hsp Hfc HART Hcall
                             Hapi Hec Hx).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity|]].
      split; [cbn [fst]; pose proof (cr_backo_le C KC phi PHI0 HC HKC HPHI0 (cr_of FGz_init) f (zlen str) Hcri Hz);
              lia|].
      split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  destruct (not_writing g) eqn:Hnw; [apply Hexit; intros g' E; inversion E; subst g'; exact Hnw|].
  cbv zeta.
  destruct (zlen str >? INT_MAX) eqn:Ebig.
  { exfalso. rewrite Z.gtb_ltb in Ebig. apply Z.ltb_lt in Ebig. unfold INT_MAX in Ebig. lia. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { unfold not_writing in Hnw. apply orb_false_iff in Hnw as [H1 _]. apply negb_false_iff in H1.
    apply Z.eqb_eq in H1. exact H1. }
  rewrite gbind_mbind.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hf as [[Hfile _] _]. cbn in Hfile. subst file.
  pose proof (Forall_inv HBs) as HB1. cbv beta iota in HB1. destruct (HB1 ltac:(lia)) as [Hacc0 Hrng0].
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (ps_w1 g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc P
              str) cf Hms HAp).
  - intros ms <-. exact (gzputs_w1 g (addr (g_self g)) P str ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                           s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv (conj Hf eq_refl) Hstr Hsl HPsp Hlo
                           Hsp Hfc HART Hcall Hapi Hnw).
  - intros ms' c' (m1 & x3 & x4 & x19 & -> & Henv1 & Hfr1 & WM1 & Hmi1 & HART1 & Hstk1 & (junk & FR1) & Hf1
                   & Hstr1 & Hsl1 & MU1) HA1.
    (* gz_error(state, Z_OK, NULL) (jal at 0x8a068) by HERR, with Orest := ps_orest g *)
    pose proof Hf1 as [[_ Hrel1] Hok1]. destruct (Hok1 g eq_refl) as [Hgok1 [Hnz1 Hhi1]].
    destruct Hrel1 as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                       p1 & p2 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hzz1 & Hdisj1 & Hrng1).
    pose proof (ps_orest_len g (fun i _ => Hiblen i)) as Hlen9.
    assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (ps_orest g)).
    { unfold ps_orest. apply in_or_app. right. left. reflexivity. }
    assert (Hincl : incl (ps_orest g) (gz_owned dblocks iblocks g)).
    { intros x Hx. unfold ps_orest, gz_owned in *. apply in_app_or in Hx. apply in_or_app.
      destruct Hx as [Hx|Hx]; [left; exact Hx| right]. destruct Hx as [Hx|Hx]; [left; exact Hx| right].
      apply in_or_app. right. exact Hx. }
    assert (HOr : Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g))
                    (fp_of addr (ps_orest g))).
    { pose proof Hdisj1 as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
      destruct Hd as [Hd _]. unfold fp_of. apply (incl_Forall (incl_map _ Hincl)).
      refine (Forall_impl _ _ Hd). intros [x y] H. cbn in H |- *. lia. }
    assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
    { intros p bs Em. rewrite Forall_forall in Hrng1.
      assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
      { unfold gz_fp, gz_allocs, gz_owned, fp_of. rewrite Em. cbn [map]. right. apply in_map_iff.
        exists (p, zlen bs + 1). split; [reflexivity|].
        apply in_or_app. right. right. apply in_or_app. left. left. reflexivity. }
      specialize (Hrng1 _ Hin). cbn [fst snd] in Hrng1. unfold zlen in Hrng1. lia. }
    destruct (Hapi g eq_refl) as (_ & Hwa0 & _). destruct (Hwa0 Hmw) as (_ & _ & _ & Hmok & _).
    pose proof Hgok1 as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Herr0&_&_&_&_&_&Hpf&Hpl&_).
    pose proof (HERR g Z_OK None 0 (ps_orest g) nxt inp outp start skip how eof past rst pad0 pad1
                  ltac:(unfold in_int, Z_OK; lia) Herr0 Hnz1 ltac:(unfold GZ_STATE_SIZE in *; lia) Hpl Hpin Hlen9 HOr
                  Hmok Hmr) as HE.
    cbv zeta in HE. rewrite Hpc_e in HE.
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    16: exact HA1.
    { exact HE. }
    { apply (ps_envA_perm Σ c s m1 (owned (Some g))); [exact (ps_owned_perm g)|].
      split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]. }
    { split; [exact Hhead1|]. split; [split; [exact (proj1 (proj1 (proj2 (proj2 (proj2 Hmem1)))))| exact Hpf]|].
      split; [reflexivity|]. split; [rewrite ?gzw_wz; reflexivity| reflexivity]. }
    { constructor. }
    { rewrite Esp. lia. }
    { rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    { exact Hfc. }
    { exact (pin_fdfs_only PMc (cfg_model cf) Hfd). }
    { exact (pin_mat_stable PMc (cfg_model cf) Hms). }
    { exact HART1. }
    { split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    { rewrite Esp. lia. }
    { lia. }
    { pose proof Hf as [_ Hok0]. destruct (Hok0 g eq_refl) as [Hgok0 _].
      pose proof Hgok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk0 & _ & _ & Hai0 & _).
      pose proof (cr_byteso_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g (zlen str) Hcri Hz
                    ltac:(lia) ltac:(lia)).
      lia. }
    { lia. }
    intros g' st1 cf1 (Σe & HAe & Hfre & Hcre & Hsp0e & Hvshe & Hlve & Hlke).
    (* gz_error's return to strlen's entry: mv s2,s1; mv a0,s1; jal strlen *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σe (fun _ => True) (cfg_model cf1) _
             (fun ms => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F2 : bvmap 5 word) (fc2 : bv 32)
                               (m2 : mem),
                ms = entry_st (wz 0x99818) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g))) (wz P)
                       (wz P) a1 a2 a3 a4 a5 a6 a7 (wz P) x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F2 fc2 0x47384 m2
                /\ frm0 fc2
                /\ env_A addr env cl_live cl_frames RT Σe c st1 m2
                     ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ ps_orest g) (wz (bv_unsigned sp + -48)) tp lo
                /\ frame c s st1 m1 m2 (wz (bv_unsigned sp + -48)) []
                /\ keeps bsegs ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                                 :: fp_of addr (ps_orest g)) m1 m2
                /\ err_result g Z_OK g' /\ g_msg g' = None /\ msg_ok g'
                /\ rw_cells bsegs m2 (addr (g_self g))
                     (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
                /\ rt_after_f RT Σe (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 m2)
             cf1 mat_stable_true (asta_pin RT Σe _ _ cf1 HAe)).
    { intros ms [Hp Ha]. destruct Hp as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 &
                                         fc2 & m2 & -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
      replace (ret_pc (wz 0x9980c)) with (wz 0x9980c) by (apply bv_eq; vm_compute; reflexivity).
      zstep. zstep. zstep.
      apply evt_done. do 17 eexists. split; [reflexivity|].
      destruct HR2 as (He2 & Hmo2 & Hn2 & Hh2 & _).
      split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|]. split; [exact Hkp2|].
      split; [exact He2|]. split; [exact (Hn2 eq_refl)|]. split; [exact Hmo2|]. split; [exact Hh2|]. rewrite <- Esp. exact Ha. }
    intros ms2 c2 (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & -> & Hfc2 &
                   Henv2 & Hfr2 & Hkp2 & Her2 & Hm2 & Hmo2 & Hh2 & Haft2) HA2.
    rewrite <- (ps_owned_err g g' Her2 Hm2) in Henv2.
    destruct Haft2 as (HART2 & Hmi2 & Hstk2). rewrite Esp in Hstk2.
    pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans2 & Lmono2 & Labove2 & _).
    assert (Hstr2 : GzContracts.cstr bsegs m2 P str).
    { destruct Hstr1 as [HB HF]. split; [| exact HF]. eapply bytes_at_agree; [exact HB|].
      intros x Hx. eapply Labove2; [exact Hfr2| rewrite Esp; lia| exact I]. }
    assert (Hsl2 : str_slackA m2 P str).
    { destruct Hsl1 as (sl & HB & H8). exists sl. split; [| exact H8]. eapply bytes_at_agree; [exact HB|].
      intros x Hx. eapply Labove2; [exact Hfr2| rewrite Esp; unfold zlen in *; lia| exact I]. }
    (* strlen(s): a pure callee, through ASan's interceptor *)
    pose proof (Hstrlen (owned (Some g')) P str) as HS. unfold call_contract_A in HS. rewrite Hpcs in HS.
    eapply (implMA_pure_seq nstep Hnobs (zlen str) st1).
    { apply (HS (wz 0x99818) (wz (bv_unsigned sp + -48)) gp tp u0 u1 u2 (wz (addr (g_self g))) (wz P) (wz P)
               b1 b2 b3 b4 b5 b6 b7 (wz P) x19 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2 c st1 lo Σe
               (WalkB.pin (fun _ => True) (cfg_model cf1)) c2).
      - exact Henv2.
      - split; [exact Hstr2|]. split; [right; right; rewrite Esp; lia|]. split; [exact Hsl2| reflexivity].
      - apply (bs_stack_after RT AF Σ Σe m1 m2 (bv_unsigned sp + -48) _ HART1 HART2 Hsp0e Hvshe ltac:(lia)).
        + constructor; [cbn; lia| constructor].
        + exact (bs_push RT AF Σ m m1 (bv_unsigned sp + -48) (bv_unsigned sp) _ HART MU1 ltac:(lia) HBs).
      - rewrite Esp. lia.
      - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc2.
      - exact (pin_fdfs_only _ (cfg_model cf1) fdfs_only_true).
      - exact (pin_mat_stable _ (cfg_model cf1) mat_stable_true).
      - exact HART2.
      - split; [rewrite Esp; exact Hstk2|]. split; [rewrite Hsp0e; exact Hsp0|].
        split; [rewrite Esp; unfold RT_STACK; lia|].
        split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - rewrite Esp, (rt_ceil_vsh RT Σ Σe Hvshe). lia.
      - rewrite Hfre. lia.
      - pose proof Hf as [_ Hok0]. destruct (Hok0 g eq_refl) as [Hgok0 _].
        pose proof Hgok0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsk0 & _ & _ & Hai0 & _).
        pose proof (cr_byteso_nonneg C KC phi PHI0 HC HKC Hphi HPHI0 (cr_of FGz_init) g (zlen str) Hcri Hz
                      ltac:(lia) ltac:(lia)).
        lia.
      - lia.
      - exact HA2. }
    intros c3 (Σ1 & HA3 & Hfr1' & Hcr1' & Hsp01' & Hvsh1' & Hlv1' & Hlk1').
    (* strlen's return to gz_write's entry *)
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model c3) _
             (ps_w2 g' st1 m2 c lo Σ1 P str sp gp tp x19 s4 s5 s6 s7 s8 s9 s10 s11) c3 mat_stable_true
             (asta_pin RT Σ1 _ _ c3 HA3)).
    { intros ms Hms3. pose proof Her2 as (h2' & e2' & mg2' & Eg2 & _ & _). subst g'.
      exact (gzputs_w2 (set_msg mg2' (set_err e2' (set_have h2' g))) st1 m2 c lo Σ1 P str sp gp tp (wz P) x19 s4 s5 s6 s7 s8 s9 s10 s11 ms Hlen Esp Hms3). }
    intros ms3 c4 (m3 & v0 & v1 & v2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & Hfc3 & Henv3 &
                   Hfr3 & Hkp3 & HART3 & Hmi3 & Hstk3) HA4.
    pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                         & Lcsep & Lcw).
    assert (Hfr13 : frame c s st1 m m3 sp []).
    { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1
               (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Esp; lia) (fun x H => H))
                  (Lmono _ _ _ _ _ sp _ [] [] Hfr3 ltac:(rewrite Esp; lia) (fun x H => H)))). }
    assert (FR3 : rw_cells bsegs m3 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree bsegs m2 m3 _ _
               (rw_cells_agree bsegs m1 m2 _ _ FR1
                  (fun x Hx => Labove _ _ _ _ _ _ _ x Hfr2 ltac:(rewrite Esp; lia) I))).
      intros x Hx. eapply Labove; [exact Hfr3| rewrite Esp; lia| exact I]. }
    assert (Hstr3 : GzContracts.cstr bsegs m3 P str).
    { destruct Hstr2 as [HB HF]. split; [| exact HF]. eapply bytes_at_agree; [exact HB|].
      intros x Hx. eapply Labove; [exact Hfr3| rewrite Esp; lia| exact I]. }
    pose proof (ps_gzf_err g g' st1 m1 m2 nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
                  Hzs1 Hfields1 Hmem1 Hzz1 Hdisj1 Hrng1 Hapi Hgok1 Hmw Hnz1 Hhi1 Her2 Hm2 Hkp2 Hh2) as Hf2.
    pose proof (ps_api_err g g' Hapi Hmw Her2 Hm2) as Hapi2.
    pose proof (ps_cr_err (cr_of FGz_init) (zlen str) g g' Her2) as (Ecr2 & Eu2 & Emd2 & Efd2 & Edr2 & Epos2 & Estrm2 &
                                                                     Es2 & Esk2 & Esq2 & Eio2 & Esz2 & _).
    assert (Hmw2 : g_mode g' = GZ_WRITE) by (rewrite Emd2; exact Hmw).
    assert (Hf3 : gzf st1 m3 (addr (g_self g)) (Some g')).
    { eapply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri);
        [exact Hf2 | exact (proj1 (Hapi2 g' eq_refl)) | first [exact Hkp3 | rewrite Es2; exact Hkp3]]. }
    destruct (Hapi2 g' eq_refl) as (Hsrc & Hwa & _).
    destruct (Hwa Hmw2) as (Hfresh & Hroom0 & _ & Hmsg & Hout & _).
    pose proof (Hwrite g' (addr (g_self g')) P (zlen str) str) as HW.
    rewrite Hpcw in HW.
    rewrite (cr_byteso_write C KC phi PHI0 (cr_of FGz_init) g (zlen str) Hmw) in Hcr.
    rewrite gbind_mbind.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    * apply HW; [lia | reflexivity | | exact Hmw2 | | exact Hfresh | exact Hmsg | exact Hout
                | exact Hsrc | exact Hroom0 | exact (ps_sz_err g g' Her2 Hszf) | ].
      -- destruct Hstr3 as [_ HF]. eapply Forall_impl; [| exact HF]. intros x Hx. cbv beta in *. lia.
      -- intros g1 E. injection E as <-. rewrite Epos2, Esq2, Esk2. exact (Hroom g eq_refl).
      -- rewrite Esk2, Esq2, (gz_ok_seek g Hgok1). intros Hk. destruct (Z.eqb_spec (g_skip g) 0); [contradiction| discriminate].
    * exact Henv3.
    * split; [split; [first [exact Hf3 | rewrite Es2; exact Hf3]| reflexivity]|].
      split; [destruct Hstr3 as [HB _]; unfold gz_bytes in HB; rewrite map_app in HB; apply bytes_at_app in HB;
              exact (proj1 HB)|].
      split; [reflexivity|]. split; [reflexivity|]. split; [left; rewrite Esp; lia|].
      split; [rewrite Efd2; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 (Hwok g eq_refl Hmw))|]. split; [exact HP0|].
      first [lia | split; [lia| exact (errno_frameP _ _ _ _ _ _ Hfr13 Hec)]].
    * (* gz_write's buffer is the string, on the stack above gzputs's frame *)
      cbv beta. constructor; [| constructor]. cbv beta iota. intros Hn.
      exact (bs_stack_sub RT AF Σ Σ1 m m3 (bv_unsigned sp) P (zlen str + 1) (zlen str) HART HART3
               ltac:(congruence) ltac:(congruence)
               ltac:(unfold RT_STACK in *; lia) HPsp ltac:(lia) ltac:(lia) Hacc0 Hrng0).
    * rewrite Esp. lia.
    * rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    * exact Hfc3.
    * exact (pin_fdfs_only _ (cfg_model c3) fdfs_only_true).
    * exact (pin_mat_stable _ (cfg_model c3) mat_stable_true).
    * exact HART3.
    * split; [rewrite Esp; exact Hstk3|]. split; [rewrite Hsp01', Hsp0e; exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    * rewrite Esp, (rt_ceil_vsh RT Σ Σ1) by congruence. lia.
    * rewrite Hfr1', Hfre. lia.
    * first [rewrite Ecr2; lia | lia | idtac "CREDIT"; fail].
    * lia.
    * exact HA4.
    * intros [g2 r2] s' cf' (Σ2 & HA5 & Hfr2' & Hcr2' & Hsp02' & Hvsh2' & Hlv2' & Hlk2'). cbv beta iota.
      cbv beta in Hcr2'. cbn [fst] in Hcr2'.
      rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf') _
               (ps_post Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (zlen str)
                  (addr (g_self g)) (Some g2, if negb (zlen str =? 0) && (r2 =? 0) then -1 else r2) s') cf'
               mat_stable_true (asta_pin RT Σ2 _ _ cf' HA5)).
      -- intros ms4 Hms4.
         pose proof (gzputs_w3 g g' P str (g2, r2) Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x19
                       m m3 c s st1 s' lo junk ms4 Hlen Henv0 Htp Hfr13 FR3 Hapi2 Hmw2 Emd2 Efd2 Eu2 Epos2
                       (ps_sz_err g g' Her2) ltac:(lia) Hsp63
                       ltac:(pose proof (af_sp0_range RT AF Σ m HART); unfold TP_A, SEGTOP_A, STACK_WIN in *; lia)
                       ltac:(first [exact Hms4 | rewrite Es2; exact Hms4])) as Hw3.
         first [exact Hw3 | rewrite Es2 in Hw3; exact Hw3].
      -- intros c5 H. destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c5 H) as [HA' _].
         exists Σ2. split; [exact HA'| split; [congruence|]].
         split; [cbn [fst]; ps_backo_write HA' g g2 Hmw;
                 rewrite ?(cr_byteso_write _ _ _ _ _ g _ Hmw) in *; rewrite ?Ecr2 in *; lia|].
         split; [congruence| split; [congruence| split; [lia|]]].
         rewrite <- (ps_owned_err g g' Her2 Hm2) in Hlke.
         exact (live_keep_trans _ _ _ _ _ _ _ (ps_lk_perm _ _ _ _ _ (ps_owned_perm g) Hlke)
                  (live_keep_trans _ _ _ _ _ _ _ Hlk1' Hlk2')).
Qed.

End Gzputs.
