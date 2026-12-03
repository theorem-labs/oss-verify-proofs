(* SPDX-License-Identifier: MIT *)

(* 1.4's gz_write (0x891cc) has a
   160-byte frame, so the five stack bounds say 160, not 144.  It calls
   gz_init, gz_zero, __asan_memcpy and gz_comp (calls_a3 on the e14 image) and no gz_error, so no other Section
   line changes; gz_write_stmtA is r3's, unchanged . *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzBWTac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB ArtKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB GzWriteCallsB PGzzeroB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The stepper's range side goal: linear arithmetic on the plain arithmetic facts only (the library's own pruned
    call); a range that does not hold then fails at once instead of after a second call on the whole context. *)
Local Ltac flia ::= pgzbw_flia ltac:(idtac; pgzbw_lia_p).
(** Address match of a load against a stored read. Two words are different, so their equality is false, when
    (1) they are the same base plus two literal offsets that differ modulo 2^64, or
    (2) they are two shadow addresses ((X + k1) >> s) + C and ((X + k2) >> s) + C with the same X, s and C and
        2^s <= |k1 - k2| < 2^s * (2^64 - 1): the two shifted values then differ by at least 1 and by at most
        |k1 - k2| / 2^s + 1, which is less than 2^64.
    There word_eq_tac fails at once (the next stored read is then tried, as before) instead of after its
    linear-arithmetic calls on the whole context. The terms are read syntactically only: a word through Z_to_bv 64 or
    a definition that unfolds to it (wz, wa), the base and the offsets by the library's own sb_split, the shift by one
    match on Z.shiftr. Every other equality goes to the library's four alternatives, unchanged and in their order. *)
Local Ltac zbw3_warg a k :=
  let a1 := eval cbv beta in a in
  lazymatch a1 with
  | Z_to_bv 64 ?E => k E
  | ?f ?E => unify f (Z_to_bv 64); k E
  end.
Local Ltac zbw3_apart1 E E' :=
  sb_split E ltac:(fun X d _ =>
    sb_split E' ltac:(fun X' d' _ =>
      constr_eq X X';
      let r := eval vm_compute in (Z.eqb ((d - d') mod 2^64)%Z 0%Z) in
      lazymatch r with false => idtac end)).
Local Ltac zbw3_apart2 E E' :=
  sb_split E ltac:(fun S C _ =>
    sb_split E' ltac:(fun S' C' _ =>
      constr_eq C C';
      lazymatch S with Z.shiftr ?Y ?s =>
      lazymatch S' with Z.shiftr ?Y' ?s' =>
        constr_eq s s'; let s0 := zlit s in
        sb_split Y ltac:(fun X k _ =>
          sb_split Y' ltac:(fun X' k' _ =>
            constr_eq X X';
            let r := eval vm_compute in
              (andb (Z.leb (2 ^ s0) (Z.abs (k - k'))) (Z.ltb (Z.abs (k - k')) (2 ^ s0 * (2 ^ 64 - 1))))%Z in
            lazymatch r with true => idtac end))
      end end)).
Local Ltac zbw3_apart :=
  lazymatch goal with |- @eq _ ?a ?a' =>
    first [ zbw3_warg a ltac:(fun E => zbw3_warg a' ltac:(fun E' => zbw3_apart1 E E'))
          | zbw3_warg a ltac:(fun E => zbw3_warg a' ltac:(fun E' => zbw3_apart2 E E')) ]
  end.
Local Ltac word_eq_tac ::= tryif zbw3_apart then fail else pgzbw_weq.
(** A store's footprint inside its window (zt_ins of Lib/Tac.v:811 with one guard; the body is GzBW/PGzBWTac.v's pgzbw_zt_ins): after
    `unfold zins` the goal is `inside W a n`, a disjunction over the window list (Lib/Frame.v:30) that linear
    arithmetic reads as an opaque proposition; the first two alternatives of the footprint's assert (lia, and slia
    after simpl_sizes) can close it only from contradictory hypotheses, so they are skipped while the goal mentions
    inside, and the third (cbn [inside] first, then slia) closes it, as it does in the base text. *)
Local Ltac zbw3_noinside := lazymatch goal with |- context [inside] => fail | |- _ => idtac end.
Local Ltac zt_ins Wq A sT k kfail ::= pgzbw_zt_ins ltac:(idtac; zbw3_noinside) Wq A sT k kfail.
(** GzP/GzComp's [le8_bytes_unique] and [bytes_at_lsub], at the ASan image. *)
Lemma le8_bytes_uniqueA : forall m A v w, bytes_at bsegs m A (le8 v) -> bytes_at bsegs m A (le8 w) -> v = w.
Proof.
  intros m A v w (_ & _ & Hv) (_ & _ & Hw).
  assert (E : le8 v = le8 w).
  { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
    - rewrite <- (Hv i), <- (Hw i) by (rewrite length_le8; lia). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 v) i)), (proj2 (nth_error_None (le8 w) i)) by (rewrite length_le8; lia).
      reflexivity. }
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 w), E. reflexivity.
Qed.

(** GzP/GzComp's [swrap32_id]. *)
Lemma swrap32_idA : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 v = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma bytes_at_lsubA : forall m A l off n, bytes_at bsegs m A (gz_bytes l) -> 0 <= off -> 0 <= n -> off + n <= zlen l ->
  bytes_at bsegs m (A + off) (gz_bytes (lsub l off n)).
Proof.
  intros m A l off n Hb Ho Hn Hl. unfold lsub, zlen, gz_bytes in *.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in Hb. rewrite map_app in Hb. apply bytes_at_app in Hb.
  destruct Hb as [_ Hb]. rewrite length_map, length_firstn in Hb.
  replace (Z.of_nat (Init.Nat.min (Z.to_nat off) (length l))) with off in Hb by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in Hb. rewrite map_app in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Section Gzwrite.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = munr.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGz_write = 0x9880c.
Hypothesis Hpci : pc_of FGz_init = 0x9a0a4.
Hypothesis Hpcz : pc_of FGz_zero = 0x99320.
Hypothesis Hpcc : pc_of FGz_comp = 0x9a984.
Hypothesis Hpcm : cpc_of CMemcpy = 0x56eec.
Hypothesis Hstk_i : 160 + stack_of FGz_init <= stack_of FGz_write.
Hypothesis Hstk_z : 160 + stack_of FGz_zero <= stack_of FGz_write.
Hypothesis Hstk_c : 160 + stack_of FGz_comp <= stack_of FGz_write.
Hypothesis Hstk_m : 160 + cstack_of CMemcpy <= stack_of FGz_write.
Hypothesis Hstk_rt : 160 + RT_STACK <= stack_of FGz_write.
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
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis Halign : law_owned_align addr env.  (* B (UBSan): the handle alignment arm, as in PGzzeroB / PGzinitB *)
(* gz_write_stmtA's post asks errno's cell (errno_cellA) after gz_init returns;
   the same two Section facts as PGzzeroB, PGzputsB s3 and PGzflushB s4; producers GzApiInstW's
   gA_client_keep / gA_cl_errnoW *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
(** cl_push law 8: a call keeps the client's fake frames, their bytes below each frame's last 8 bytes and
    their shadow, outside its client footprint (gzputc hands gz_write its buffer in its own fake frame).  The shadow
    case is for a frame at a non-negative address (the instance's law 8, HarnessLawsB's [gA_frame_fframe]). *)
Hypothesis Hkeptf : forall c s s' m m' sp X f k (x : word), frame c s s' m m' sp X -> In (f, k) (cl_frames c) ->
  (f <= bv_unsigned x < f + fs_size k - 8 \/ 0 <= f /\ shad f <= bv_unsigned x < shad (f + fs_size k)) ->
  outside X (bv_unsigned x) -> m' x = m x.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hfki : (fk_of FGz_init <= fk_of FGz_write)%nat.
Hypothesis Hfkz : (fk_of FGz_zero <= fk_of FGz_write)%nat.
Hypothesis Hfkc : (fk_of FGz_comp <= fk_of FGz_write)%nat.
(** gz_init's live chunks at most gz_write's; gz_zero and gz_comp run once the buffers exist, with none
    ([gz_zero_stmt2A], [gz_comp_stmt2A]). *)
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hlvi : (lv_of FGz_init <= lv_of FGz_write)%nat.
(** The credit terms' parameters (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.

Local Notation Phi := (gz_Phi C KC phi).
(** gz_write's whole credit for the entry handle and its bytes. *)
Local Notation CW := (cr_bytesa C KC phi PHI0 (cr_of FGz_init)).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gz_relA := (GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_write's result, [gz_write_stmtA]'s text, for the entry handle [g] and [len] bytes. *)
(** errno's cell across a call with no client writes. *)
Lemma errno_frameW : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Cl Hcl_errno Hclkeep Hfkc Hfki Hfkz Hlvi St client fk_of frame lv_of.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Definition zw_R (g : G) (len file : Z) : G * Z -> St -> mem -> word -> Prop :=
  fun r0 s0' m0' a0' => res_w file r0 s0' m0' a0' /\ w_back g (fst r0) /\ gz_used (fst r0) <= gz_used g + len
                        /\ (snd r0 = 0 \/ snd r0 = len) /\ g_direct (fst r0) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                        /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) ->
                            s_ain (g_strm (fst r0)) <> 0 -> in_off (fst r0) = 0)
                        /\ sz_keep (Some g) (Some (fst r0)) /\ errno_cellA m0'.

(** gz_write's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition zw_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (g : G) (len file : Z) (r : G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 c s m lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0))) (zw_R g len file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** gz_write's post as a model continuation's [Q] (from the entry's runtime state [Σ0]). *)
Definition zw_Q (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (g : G) (len file : Z) : G * Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (zw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - CW g len + cr_back C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGz_write)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

(** What gz_write keeps of its entry handle [g] in the current one [gh], [d] of its bytes in (as
    [wk] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v). *)
Definition wk (g gh : G) (d : Z) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x g) <= x_pos (g_x gh) /\ gz_used gh <= gz_used g + d
  /\ src_ok gh /\ room_ok gh
  /\ ((s_ain (g_strm g) <> 0 -> in_off g = 0) -> s_ain (g_strm gh) <> 0 -> in_off gh = 0)
  /\ sz_keep (Some g) (Some gh)
  /\ ((src_in g -> src_in gh) /\ (size_want g -> size_want gh)).

(** wk's 1.4 clauses through [set_src (SrcIn v)]. *)
Lemma zw_siw_src : forall (g gh : G) v, ((src_in g -> src_in gh) /\ (size_want g -> size_want gh)) ->
  (src_in g -> src_in (set_src (SrcIn v) gh)) /\ (size_want g -> size_want (set_src (SrcIn v) gh)).
Proof using.
  intros g gh v [_ H]. split.
  - intros _. unfold src_in. destruct gh as [? ? ? ? strm]; cbn; eauto.
  - intros Hw. specialize (H Hw). unfold size_want in *. destruct gh; cbn in *; exact H.
Qed.

(** [sz_keep] carried to a handle with the same mode and size and no smaller position. *)
Lemma zw_szk : forall (g gh gh' : G), sz_keep (Some g) (Some gh) -> g_mode gh' = g_mode gh ->
  g_size gh' = g_size gh -> x_pos (g_x gh) <= x_pos (g_x gh') -> sz_keep (Some g) (Some gh').
Proof using Hlvi Hfkc Hfkz Hfki lv_of fk_of.
  intros g gh gh' K Em Es Ex H g1 E1 Hm. injection E1 as <-. rewrite Em in Hm.
  destruct (K H gh eq_refl Hm) as [S X]. rewrite Es. split; [exact S| lia].
Qed.

Definition WIA (sp tp : word) (sv : list cell) (c : Cl) (s : St) (m : mem) (lo file Bf : Z) (buf : list Z) (g : G)
    (Σ0 Σc : rts RT) (d : Z) (gh : G) (st : St) (mm : mem) (tcs : list cell) : Prop :=
  wk g gh d
  /\ env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some gh)) (wz (bv_unsigned sp + -160)) tp lo
  /\ frame c s st m mm sp ERRNO_IV
  /\ cells_size tcs = 56%nat /\ rw_cells bsegs mm (bv_unsigned sp + -160) tcs
  /\ rw_cells bsegs mm (bv_unsigned sp + -104) sv
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_relA mm file gh /\ gz_ok gh /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh
  /\ bytes_at bsegs mm Bf (gz_bytes buf)
  /\ ART RT Σc mm /\ mem_inv bsegs mm /\ stk bsegs mm lo (bv_unsigned sp + -160)
  /\ rt_frames RT Σc = rt_frames RT Σ0 /\ rt_sp0 RT Σc = rt_sp0 RT Σ0
  /\ (rt_vsh RT Σc = rt_vsh RT Σ0 /\ bv_unsigned sp <= rt_ceil RT Σ0 /\ errno_cellA mm)
  /\ rt_credit RT Σ0 - CW g (zlen buf) + (Phi gh + (C + KC) * (zlen buf - d)) <= rt_credit RT Σc
  /\ (length (rt_live RT Σc) <= length (rt_live RT Σ0) + lv_of FGz_init)%nat
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σc) (owned (Some g)) (owned (Some gh)).

(** The epilogue (B: at 0x98c98, the result already in a0; ra, s0..s11 back; the frame popped; the return.
    A's epilogue at 0x89598 began with mv a0,s11; on B every path sets a0 before its jump, and the direct path's
    end runs its own mv a0,s11 at 0x98c94 first). *)
Lemma zw_exit : forall (g gh : G) (len file Bf d r : Z) (buf : list Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m mm : mem) (lo : Z)
    (tcs : list cell)
    (r0 t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE ->
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc d gh st mm tcs ->
  frm0 fc -> 0 <= d <= len -> (r = 0 \/ r = len) ->
  lo + 160 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 ->
  evt bsegs (zw_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file (gh, r) st)
    (MS (mkR r0 (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 x1 (wz r) a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8
             x9 x10 a0 t3 t4 t5 t6)
        F (wz 0x98c58) fc None mm (seg_rom bsegs)).
Proof using Hlvi Hfkc Hfkz Hfki fk_of Hlaws client.
  intros g gh len file Bf d r buf Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm lo tcs r0 t0 t1
         t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 t3 t4 t5 t6 F fc Henv0 Hmode
         (Hwk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel' & Hok'
          & Hfresh' & Hmsg' & Houtk' & Hbf' & HART & Hmi & Hstk & _ & _ & VCx & _)
         Hfc Hd Hr Hlo Hsp63 Hnz Hhi.
  pose proof Hwk as (_ & _ & _ & _ & _ & _ & Hszk & Hsik).
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs160 : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FRt) as Hst1. rewrite Htcs in Hst1. change (Z.of_nat 56) with 56 in Hst1.
  replace (bv_unsigned sp + -160 + 56) with (bv_unsigned sp + -104) in Hst1 by lia.
  pose proof (stk_of_rw_cells bsegs _ _ _ FRs) as Hst2. unfold zsv in Hst2.
  cbn [cells_size csize Nat.add Z.of_nat] in Hst2. change (Z.of_nat 104) with 104 in Hst2.
  replace (bv_unsigned sp + -104 + 104) with (bv_unsigned sp) in Hst2 by lia.
  pose proof (stk_merge bsegs mm _ _ _ Hst1 Hst2 ltac:(lia)) as Hsfr. clear Hst1 Hst2 FRt.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Hbf') as Kbf. clear Hbf'.
  unfold zsv in FRs.
  do 15 zstep.
  unfold keep in Ksfr, Kenv, KART, Kstk, Krel.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st mm _ sp _ tp lo s m _ Kenv Henv0); [rewrite Hs160; lia| rewrite Hs160; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr'|]. split; [apply keeps_nil|].
    destruct Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
    unfold zw_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
      split.
      - split; [exact Efile| exact Krel].
      - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE in *; lia]]. }
    split; [unfold w_back; split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [intros _ _; split; assumption| exact Hsik]]]|].
    split; [lia|]. split; [exact Hr|].
    split; [exact Edir| split; [exact Ep| split; [exact Hfl| split; [exact Hszk| exact (proj2 (proj2 VCx))]]]].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs mm lo (bv_unsigned sp + -160) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** A return, from the runtime facts alone: from a config whose machine state runs to the epilogue's post. *)
Lemma zw_retS : forall (g gh : G) (len file r : Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m : mem) (lo : Z)
    (PMc : Model -> Prop) (mo0 : Model) (Pm : machine_state -> Prop) (cf : config),
  rt_frames RT Σc = rt_frames RT Σ0 -> rt_sp0 RT Σc = rt_sp0 RT Σ0 -> rt_vsh RT Σc = rt_vsh RT Σ0 ->
  rt_credit RT Σ0 - CW g len + Phi gh <= rt_credit RT Σc ->
  (length (rt_live RT Σc) <= length (rt_live RT Σ0) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ0) (rt_live RT Σc) (owned (Some g)) (owned (Some gh)) ->
  mat_stable PMc -> ASTA RT Σc (pin PMc mo0) Pm cf ->
  (forall ms, Pm ms -> evt bsegs (zw_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file
                                    (gh, r) st) ms) ->
  implMA bsegs node nstep obsF (mret (gh, r)) st
    (zw_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hlvi Hfkc Hfkz Hfki fk_of AF.
  intros g gh len file r Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m lo PMc mo0 Pm cf Efr Esp0
         Evsh Hcrc Hlvc Hlkc HM HA Hev.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σc PMc mo0 Pm _ cf HM HA Hev).
  intros c' H. destruct (asta_unpin RT Σc PMc mo0 _ c' H) as [HA' _].
  exists Σc. split; [exact (asta_true RT Σc PMc _ c' HA')|].
  split; [exact Efr|]. split; [unfold cr_back; cbn [fst]; exact Hcrc|].
  split; [exact Esp0| split; [exact Evsh| split; [lia| exact Hlkc]]].
Qed.

(** A return: from a config whose machine state runs to the epilogue's post. *)
Lemma zw_ret : forall (g gh : G) (len file Bf d r : Z) (buf : list Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m mm : mem) (lo : Z)
    (tcs : list cell) (PMc : Model -> Prop) (mo0 : Model) (Pm : machine_state -> Prop) (cf : config),
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc d gh st mm tcs ->
  zlen buf = len -> d <= len ->
  mat_stable PMc -> ASTA RT Σc (pin PMc mo0) Pm cf ->
  (forall ms, Pm ms -> evt bsegs (zw_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file
                                    (gh, r) st) ms) ->
  implMA bsegs node nstep obsF (mret (gh, r)) st
    (zw_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using HKC HC Hlvi Hfkc Hfkz Hfki fk_of AF.
  intros g gh len file Bf d r buf Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm lo tcs PMc mo0
         Pm cf HZ Ebl Hdl HM HA Hev.
  pose proof HZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Efr & Esp0 & VC & Hcrc & Hlvc
                    & Hlkc).
  rewrite Ebl in Hcrc.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σc PMc mo0 Pm _ cf HM HA Hev).
  intros c' H. destruct (asta_unpin RT Σc PMc mo0 _ c' H) as [HA' _].
  exists Σc. split; [exact (asta_true RT Σc PMc _ c' HA')|].
  split; [exact Efr|].
  split; [unfold cr_back; cbn [fst]; eapply cr_less; [| exact Hcrc];
          assert (0 <= (C + KC) * (len - d)) by (apply Z.mul_nonneg_nonneg; lia); lia|].
  split; [exact Esp0| split; [exact (proj1 VC)| split; [lia| exact Hlkc]]].
Qed.

(** KitAW's [bs_stack_sub] for any piece of such a buffer (the copy loop hands memcpy [buf]'s bytes from [d] on). *)
Lemma bs_stack_mid : forall Σ Σ' (m m' : mem) (sp B n B' n' : Z), ART RT Σ m -> ART RT Σ' m' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_sp0 RT Σ - STACK_WIN <= sp -> sp <= B -> 0 < n ->
  B <= B' -> 0 <= n' -> B' + n' <= B + n -> acc bsegs m B n -> rng_class RT Σ B n ->
  acc bsegs m' B' n' /\ rng_class RT Σ' B' n'.
Proof using Hlvi Hfkc Hfkz Hfki lv_of fk_of AF.
  intros Σ Σ' m m' sp B n B' n' HART HART' Esp0 Evsh Hsp HB Hn HB' Hn' Hn'' Hacc Hrng.
  pose proof (af_sp0_range RT AF Σ m HART) as S0.
  assert (Hst : rt_sp0 RT Σ - STACK_WIN + 64 <= B /\ B + n <= USTACK_TOP - 10).
  { destruct Hrng as [(p & k & Hp & H1 & H2) | [(f & k & Hf & H1 & H2) | [Hs | (H1 & H2)]]].
    - pose proof (af_live_range RT AF Σ m p k HART Hp) as (_ & P1 & _). lia.
    - pose proof (af_frames_range RT AF Σ m f k HART Hf) as (_ & P1 & _). lia.
    - exact Hs.
    - unfold SEGTOP_A, STACK_WIN in *. lia. }
  split.
  - pose proof (art_acc_stack_keep RT AF Σ Σ' m m' B n HART HART' Evsh Esp0 ltac:(lia) ltac:(lia) Hacc) as Hacc'.
    intros i Hi. replace (B' + i) with (B + (B' - B + i)) by lia. apply Hacc'. lia.
  - right. right. left. rewrite Esp0. lia.
Qed.

(** A caller's buffer in one of the client's fake frames ([ubufA]'s second case), across a stretch the frame law
    covers with no client footprint: its bytes and its shadow stay ([Hkeptf]), so its addressability too. *)
Lemma fbuf_bytes : forall c s s' (m m' : mem) sp f k B bs, frame c s s' m m' sp [] -> In (f, k) (cl_frames c) ->
  f <= B -> B + Z.of_nat (length bs) <= f + fs_size k - 8 -> bytes_at bsegs m B bs -> bytes_at bsegs m' B bs.
Proof using Hlvi Hfkc Hfkz Hfki lv_of fk_of Hkeptf.
  intros c s s' m m' sp f k B bs HF Hin H1 H2 Hb. apply (bytes_at_agree bsegs m m' _ _ Hb).
  intros x Hx. apply (Hkeptf c s s' m m' sp [] f k x HF Hin); [left; lia| exact I].
Qed.

Lemma fbuf_acc : forall c s s' (m m' : mem) sp f k B n, frame c s s' m m' sp ERRNO_IV -> In (f, k) (cl_frames c) ->
  0 <= f -> f <= B -> B + n <= f + fs_size k - 8 -> acc bsegs m B n -> acc bsegs m' B n.
Proof using Hlvi Hfkc Hfkz Hfki lv_of fk_of Hkeptf.
  intros c s s' m m' sp f k B n HF Hin H0 H1 H2 Ha i Hi.
  destruct (Ha i Hi) as (b & Hb & Hs). exists b. split; [| exact Hs].
  apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. cbn [length Z.of_nat] in Hx.
  assert (D1 : f / 8 <= (B + i) / 8) by (apply Z.div_le_mono; lia).
  assert (D2 : (B + i) / 8 <= (f + fs_size k + (-1) * 8) / 8) by (apply Z.div_le_mono; lia).
  rewrite Z.div_add in D2 by lia.
  pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)) as D0.
  apply (Hkeptf c s s' m m' sp ERRNO_IV f k x HF Hin).
  - right. split; [exact H0|]. unfold shad in *. lia.
  - unfold ERRNO_IV, TP_A, shad, SHB in *. cbn [outside]. split; [| exact I]. lia.
Qed.

(** The caller's buffer across a stretch the frame law covers, at a stack pointer at or below [sp] and with no
    client footprint: above [sp] by [law_frame_above], in a client frame by [Hkeptf]. *)
Lemma ubuf_buf : forall c s s' (m m' : mem) (sp sp' : word) Bf len (buf : list Z), ubufA cl_frames c sp Bf len ->
  zlen buf <= len -> bv_unsigned sp' <= bv_unsigned sp -> frame c s s' m m' sp' [] ->
  bytes_at bsegs m Bf (gz_bytes buf) -> bytes_at bsegs m' Bf (gz_bytes buf).
Proof using Hlvi Hfkc Hfkz Hfki lv_of fk_of Hkeptf Hlaws client env addr ptr.
  intros c s s' m m' sp sp' Bf len buf [HB | (_ & f & k & Hin & H1 & H2)] Hl Hsp HF Hb.
  - pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
    apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. eapply Labove; [exact HF| lia| exact I].
  - apply (fbuf_bytes c s s' m m' sp' f k Bf (gz_bytes buf) HF Hin H1); [| exact Hb].
    unfold gz_bytes. rewrite length_map. change (Z.of_nat (length buf)) with (zlen buf). lia.
Qed.

(** [bs_stack_mid] for a caller's buffer anywhere [ubufA] allows: in a client frame, its addressability by the frame
    law since the entry ([fbuf_acc]) and its class by the frame's (a client frame is the runtime's, [env_A]). *)
Lemma ubuf_mid : forall c s st Σ Σ' (m m' : mem) (sp : word) B n B' n', ubufA cl_frames c sp B n ->
  ART RT Σ m -> ART RT Σ' m' -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  rt_sp0 RT Σ - STACK_WIN <= bv_unsigned sp -> 0 < n -> B <= B' -> 0 <= n' -> B' + n' <= B + n ->
  acc bsegs m B n -> rng_class RT Σ B n -> frame c s st m m' sp ERRNO_IV -> incl (cl_frames c) (rt_frames RT Σ') ->
  acc bsegs m' B' n' /\ rng_class RT Σ' B' n'.
Proof using Hlvi Hfkc Hfkz Hfki lv_of fk_of AF Hkeptf.
  intros c s st Σ Σ' m m' sp B n B' n' [HB | (_ & f & k & Hin & H1 & H2)] HART HART' Esp0 Evsh Hsp Hn HB' Hn' Hn''
    Hacc Hrng HF Hinc.
  - exact (bs_stack_mid Σ Σ' m m' (bv_unsigned sp) B n B' n' HART HART' Esp0 Evsh Hsp HB Hn HB' Hn' Hn'' Hacc Hrng).
  - split.
    + pose proof (fbuf_acc c s st m m' sp f k B n HF Hin
        ltac:(destruct (af_frames_range RT AF Σ' m' f k HART' (Hinc _ Hin)) as (Hf & _); lia) H1 H2 Hacc) as Ha'.
      intros i Hi. replace (B' + i) with (B + (B' - B + i)) by lia. apply Ha'. lia.
    + right. left. exists f, k. split; [exact (Hinc _ Hin)| lia].
Qed.

(** Where a client frame lies (a client frame is the runtime's): below the runtime's stack window, apart from every
    live chunk. *)
Lemma fbuf_loc : forall (Σ : rts RT) m c f k, ART RT Σ m -> incl (cl_frames c) (rt_frames RT Σ) ->
  In (f, k) (cl_frames c) ->
  0 < f /\ f + fs_size k <= rt_sp0 RT Σ - STACK_WIN
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> f + fs_size k <= p \/ p + n <= f).
Proof using AF Hfkc Hfki Hfkz Hlvi RT fk_of lv_of.
  intros Σ m c f k HA Hinc Hin. destruct (af_frames_range RT AF Σ m f k HA (Hinc _ Hin)) as (H1 & H2 & _ & H4).
  split; [exact H1| split; [exact H2| exact H4]].
Qed.

(** [ubuf_buf] across a stretch whose footprint is errno's cell: the caller's buffer is never there. *)
Lemma ubuf_bufE : forall (Σ : rts RT) (ma : mem) c s s' (m m' : mem) (sp sp' : word) Bf len (buf : list Z),
  ubufA cl_frames c sp Bf len -> ART RT Σ ma -> incl (cl_frames c) (rt_frames RT Σ) ->
  rt_sp0 RT Σ - STACK_WIN <= bv_unsigned sp ->
  zlen buf <= len -> bv_unsigned sp' <= bv_unsigned sp -> frame c s s' m m' sp' ERRNO_IV ->
  bytes_at bsegs m Bf (gz_bytes buf) -> bytes_at bsegs m' Bf (gz_bytes buf).
Proof using Hlvi Hfkc Hfkz Hfki lv_of fk_of Hkeptf Hlaws client env addr ptr AF.
  intros Σ ma c s s' m m' sp sp' Bf len buf HU HA Hinc Hsp0 Hl Hsp HF Hb.
  pose proof (af_sp0_range RT AF Σ ma HA) as Hr.
  destruct HU as [HB | (_ & f & k & Hin & H1 & H2)].
  - pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
    apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx. eapply Labove; [exact HF| lia|].
    unfold ERRNO_IV, TP_A, SEGTOP_A in *. cbn [outside]. split; [lia| exact I].
  - destruct (af_frames_range RT AF Σ ma f k HA (Hinc _ Hin)) as (F1 & F2 & F3 & _).
    apply (bytes_at_agree bsegs m m' _ _ Hb). intros x Hx.
    unfold gz_bytes in Hx. rewrite length_map in Hx. change (Z.of_nat (length buf)) with (zlen buf) in Hx.
    apply (Hkeptf c s s' m m' sp' ERRNO_IV f k x HF Hin); [left; lia|].
    unfold ERRNO_IV, TP_A, SEGTOP_A in *. cbn [outside]. split; [lia| exact I].
Qed.

(** errno's cell (the image's TLS) lies below the stack window (PGzzeroB's [errno_above], here without its
    section's client laws). *)
Lemma zw_errno_lo : forall (Σ : rts RT) (m : mem) (x : Z), ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= x ->
  TP_A - 160 <= x.
Proof using AF Hfkc Hfki Hfkz Hlvi RT fk_of lv_of.
  intros Σ m x HA Hx. pose proof (af_sp0_range RT AF Σ m HA) as Hr.
  unfold TP_A, SEGTOP_A in *. lia.
Qed.

Lemma zw_errno_far : forall (Σ : rts RT) (m : mem) (p n : Z), ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  TP_A - 160 <= p \/ p + n <= TP_A - 164.
Proof using AF Hfkc Hfki Hfkz Hlvi RT fk_of lv_of.
  intros Σ m p n HA Hin. pose proof (af_live_range RT AF Σ m _ _ HA Hin) as (_ & _ & Hr).
  unfold SEGTOP_A, TP_A in *. lia.
Qed.

Ltac zw_err_far E MU WM :=
  lazymatch type of MU with munch _ ?mm ?m1 =>
    refine (errno_munch mm m1 _ E MU WM _); cbn [disjoint_from]; split; [| exact I];
    match goal with
    | KA : ART RT ?S mm, Hi : In (?f, GZ_STATE_SIZE) (rt_live RT ?S) |- _ =>
        pose proof (zw_errno_far S mm f GZ_STATE_SIZE KA Hi); unfold GZ_STATE_SIZE in *; lia
    end
  end.

Ltac zw_vc_far MU WM :=
  lazymatch goal with
  | VC : (_ /\ _ /\ errno_cellA ?mm) |- (_ /\ _ /\ errno_cellA ?m1) =>
      let Ev := fresh "Ev" in let Hc0 := fresh "Hc0" in let Her := fresh "Her" in
      destruct VC as (Ev & Hc0 & Her); split; [exact Ev| split; [exact Hc0|]];
      refine (errno_munch mm m1 _ Her MU WM _); cbn [disjoint_from]; split; [| exact I];
      lazymatch goal with
      | KA : ART RT ?S mm, Hi : In (?f, GZ_STATE_SIZE) (rt_live RT ?S) |- _ =>
          pose proof (zw_errno_far S mm f GZ_STATE_SIZE KA Hi); unfold GZ_STATE_SIZE in *; lia
      end
  end.

Lemma zw_frame : forall (g : G) (file Bf len : Z) (buf : list Z) (sp tp : word) (sv tcs : list cell) (c : Cl)
    (s : St) (m m1 : mem) (lo : Z) (Σ : rts RT),
  zlen buf = len -> g_mode g = GZ_WRITE -> src_ok g -> room_ok g -> fresh_ok g -> msg_ok g -> out_ok g ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo -> gzf s m file (Some g) ->
  bytes_at bsegs m Bf (gz_bytes buf) -> ubufA cl_frames c sp Bf len -> lo + 160 <= bv_unsigned sp ->
  bv_unsigned sp < 2 ^ 63 -> bv_unsigned sp <= rt_ceil RT Σ ->
  munch [(bv_unsigned sp + -160, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> ART RT Σ m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -160) -> cells_size tcs = 56%nat -> rw_cells bsegs m1 (bv_unsigned sp + -160) tcs ->
  rw_cells bsegs m1 (bv_unsigned sp + -104) sv -> errno_cellA m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  WIA sp tp sv c s m lo file Bf buf g Σ Σ 0 g s m1 tcs.
Proof using HPHI0 HC Hlvi Hcri Hfkc Hfkz Hfki fk_of AF Hkeptf Hzri Hzrd Hlaws client.
  intros g file Bf len buf sp tp sv tcs c s m m1 lo Σ Ebl Hmode Hsrc Hrm Hfresh Hmsgok Houtok
         (Henv & Htp & Hlive & Hcl & Hcf & Hbd) Hf Hbf HspB Hlo Hsp63 Hceil MU WM Hmi1 HART1 Hst Htcs FRt FRs Herr0
         Hsp0w.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  cbn in Hfile.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -160)) tp lo Henv ltac:(rewrite Esp; lia) MUo
                WM Hmi1) as Henv1.
  destruct (Lown c s m m1 (owned (Some g)) sp tp lo Henv MUo WM Hmi1) as [_ Hfr1].
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 file g Hf Hsrc Hk1)
    as Hf1.
  destruct Hf1 as [[_ Hrel1] _].
  pose proof (ubuf_buf c s s m m1 sp sp Bf len buf HspB ltac:(lia) (Z.le_refl _) Hfr1 Hbf) as Hbf1.
  split.
  { split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact Hsrc|]. split; [exact Hrm| split; [exact (fun H => H)| split; [exact (sz_keep_refl _)| split; intros H; exact H]]]. }
  split; [split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
  split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 ltac:(lia) (fun x _ => I))|]. split; [exact Htcs|]. split; [exact FRt|]. split; [exact FRs|].
  split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
  split; [exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|]. split; [exact Houtok|].
  split; [exact Hbf1|].
  split; [exact HART1|]. split; [exact Hmi1|]. split; [exact Hst|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [split; [reflexivity| split; [exact Hceil|]]|].
  { refine (errno_munch m m1 _ Herr0 MU WM _). cbn [disjoint_from]. split; [| exact I].
    pose proof (zw_errno_lo Σ m1 lo HART1 Hsp0w). lia. }
  split; [pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 (cr_of FGz_init) g Hcri); unfold cr_bytesa, cr_bytes;
          rewrite Z.sub_0_r; lia|].
  split; [lia| exact (live_keep_refl _ _ _)].
Qed.

Definition ztcw (j0 j8 j16 j24 j32 j40 : list byte) (file : Z) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 (wz ((file + 40) ≫ 3 + 2147450880)); CB 8 j40].

Lemma zw_pro : forall (g : G) (file Bf len : Z) (buf : list Z) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
    (Σ : rts RT),
  0 <= len < 2 ^ 31 -> zlen buf = len -> g_mode g = GZ_WRITE -> src_ok g -> room_ok g -> fresh_ok g -> msg_ok g ->
  out_ok g -> env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo -> gzf s m file (Some g) ->
  bytes_at bsegs m Bf (gz_bytes buf) -> ubufA cl_frames c sp Bf len ->
  lo <= bv_unsigned sp - stack_of FGz_write -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  errno_cellA m ->
  evt bsegs
    (fun ms => (len = 0 /\ exists (m0 : mem) (j0 j8 j16 j24 j32 j40 j48 : list byte),
                  ms = MS (mkR ra (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 s0 s1 (wz 0) (wz Bf) (wz len) a3 a4
                               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz 0x98c58) fc None m0 (seg_rom bsegs)
                  /\ WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ Σ 0 g s m0
                       [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48])
               \/ (len <> 0 /\ exists (m0 : mem) (j0 j8 j16 j24 j32 j40 : list byte) (x0 : word),
                  ms = MS (mkR ra (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 s0 (wz file) x0 (wz Bf)
                               (wz len) a3 a4 a5 a6 a7 (wz (file + 40)) s3 (wz 2147450880) (wz Bf) s6 s7 s8 s9 s10
                               (wz len) t3 t4 t5 t6)
                          F (wz 0x98880) fc None m0 (seg_rom bsegs)
                  /\ WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ Σ 0 g s m0
                       (ztcw j0 j8 j16 j24 j32 j40 file)))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz file) (wz Bf) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
              t5 t6 F fc 0x9880c m).
Proof using HPHI0 HC Hlvi Hcri Hfkc Hfkz Hfki fk_of AF Hkeptf Hzri Hzrd Hlaws Halign client Hstk_rt.
  intros g file Bf len buf ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
         m c s lo Σ Hlen Ebl Hmode Hsrc Hrm Hfresh Hmsgok Houtok HenvA Hf Hbf HspB Hlo HART Hcall Hceil Herr0.
  pose proof HenvA as (Henv & _ & Hlive & _).
  pose proof Hlaws as (Lmi & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Hlo160 : lo + 160 <= bv_unsigned sp) by lia.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [_ [Hnz Hhi]].
  cbn in Hfile.
  (* B (UBSan): the handle alignment, for the and / bnez after mv s1,a0 *)
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal16. rewrite <- Hfile in Hal16.
  pose proof (zw_frame g file Bf len buf sp tp) as MKW.
  unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ HenvA) as KenvA. clear HenvA Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hbf) as Kbf. clear Hbf.
  pose proof (munch_refl [(bv_unsigned sp + -160, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 104%nat Hst.
  rename FR into FRs.
  apply (rw_cells_split_CB bsegs _ _ [] 104 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRs; [| reflexivity].
  cbn [mk_CB_cells app] in FRs.
  carve_frame 56%nat Hst.
  rename FR into FRt.
  apply (rw_cells_split_CB bsegs _ _ [] 56 junk0 [] [8; 8; 8; 8; 8; 8; 8]%nat) in FRt; [| reflexivity].
  cbn [mk_CB_cells app] in FRt.
  (* add sp,sp,-144; the 13 saves *)
  do 14 zstep.
  unfold keep in Kf, KenvA, KART, Kbf.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end).
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -160) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. unfold USTACK_TOP in *; lia. }
  (* beqz a2: an empty write *)
  zstep. brf K0.
  { assert (El : len = 0) by (first [exact K0| apply (mod64_int_eq_l _ 0 K0); lia| lia]).
    (* B: li a0,0; j 0x98c98 *)
    zstep. zstep.
    apply evt_done. left. split; [exact El|]. do 8 eexists. split; [reflexivity|].
    eapply MKW; try eassumption; try reflexivity; lia. }
  assert (Nl : len <> 0) by (first [exact K0| intro E; apply K0; rewrite E; reflexivity| lia]).
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  clear HART0.
  pose proof (keep_intro _ KART) as KART'. clear KART.
  (* B: mv s1,a0; and a0,a0,7; bnez a0 (UBSan: the handle alignment, the trap arm closed by UTrap) *)
  zstep. zstep. zstep. brf Kal; [utrap_close Kal | ].
  (* B: mv s11,a2; mv s5,a1; auipc a0; ld a0,..(a0); ld s4,0(a0); add s2,s1,40; srl a0,s2,3; add a0,a0,s4;
     sd a0,40(sp) (A: mv s11,a2; mv s4,a1; mv s1,a0; ...; ld s10,0(a0); ...; sd a0,48(sp)) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 40) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end).
  unfold keep in KART'.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -160) KART'); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. unfold USTACK_TOP in *; lia. }
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite Hfile; inversion Hlive; assumption).
  assert (Hb40 : 0 <= (file + 40) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte m1 _ _ (file + 40) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 40) 8 ltac:(lia)); lia) ltac:(lia)) as SH40.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH40 ltac:(cbn; lia)) as RD40.
  rewrite Z.add_0_r in RD40. cbn [firstn skipn] in RD40. clear SH40.
  (* lb a0,0(a0); bnez a0 *)
  zstep. zstep. first [if_lit | br K1].
  apply evt_done. right. split; [exact Nl|]. do 8 eexists. split; [reflexivity|].
  eapply MKW; try eassumption; try reflexivity; lia.
Qed.

Definition wtc (v0 v8 : word) (len file : Z) : list cell :=
  [C8 v0; C8 v8; C8 (wz 2147450880); C8 (wz len); C8 (wz (file + 40));
   C8 (wz ((file + 40) ≫ 3 + 2147450880)); C8 (wz (file + 48))].

(** The copy loop head (B 0x98970), [d] of the [len] bytes in. B: the caller's buffer pointer in s5 (A: s4); s4 and
    s6 free (the first round enters with the shadow base in s4; later rounds leave buf + d in s4 and state + 136 in
    s6). *)
Definition zwh (sp gp tp : word) (file Bf len d : Z) (mm : mem) : machine_state -> Prop :=
  fun ms => exists (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 136) ≫ 3 + 2147450880)) (wz file)
                 a0 a1 a2 a3 a4 a5 a6 a7 (wz ((file + 48) ≫ 3 + 2147450880)) (wz (file + 144)) s4v (wz (Bf + d))
                 s6v (wz (file + 16)) (wz (file + 136)) (wz ((file + 144) ≫ 3 + 2147450880))
                 (wz ((file + 16) ≫ 3 + 2147450880)) (wz (len - d)) t3 t4 t5 t6)
            F (wz 0x98930) fc None mm (seg_rom bsegs)
    /\ frm0 fc.

Lemma zw_csetup : forall (g gh : G) (len file Bf : Z) (buf : list Z) (Σ0 Σc : rts RT) (sp gp tp : word)
    (sv : list cell) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (j0 j8 j16 j24 j32 j40 : list byte)
    (ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> cells_size sv = 104%nat ->
  WIA sp tp sv c s m lo file Bf buf g Σ0 Σc 0 gh st mm (ztcw j0 j8 j16 j24 j32 j40 file) ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> lo + 160 <= bv_unsigned sp ->
  bv_unsigned sp < 2 ^ 63 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> bv_unsigned sp + 16 <= USTACK_TOP ->
  ubufA cl_frames c sp Bf len -> zlen buf = len -> 0 <= len -> frm0 fc ->
  evt bsegs
    (fun ms => exists (mm' : mem) (v0 v8 : word), zwh sp gp tp file Bf len 0 mm' ms
       /\ WIA sp tp sv c s m lo file Bf buf g Σ0 Σc 0 gh st mm' (wtc v0 v8 len file))
    (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (file + 40)) (wz (file + 144)) (wz 2147450880) (wz Bf) x6 x7 (wz (file + 136)) x9 x5 (wz len)
             t3 t4 t5 t6)
        F (wz 0x988e0) fc None mm (seg_rom bsegs)).
Proof using Hlvi Hfkc Hfkz Hfki fk_of AF Hkeptf Hzri Hzrd Hlaws client.
  intros g gh len file Bf buf Σ0 Σc sp gp tp sv c s st m mm lo j0 j8 j16 j24 j32 j40 ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5
         a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 F fc Henv0 Hsv HZ Hnz Hhi Hsep Hlo Hsp63 Hsp0 Htop HspB Ebl Hlen Hfc.
  destruct HZ as (Hwk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                  & Hok' & Hfresh' & Hmsg' & Houtk' & Hbf' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  assert (HstkF : stk bsegs mm (bv_unsigned sp + -160) (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells bsegs _ _ _ FRt) as S1. rewrite Htcs in S1.
    change (Z.of_nat 56) with 56 in S1. replace (bv_unsigned sp + -160 + 56) with (bv_unsigned sp + -104) in S1 by lia.
    pose proof (stk_of_rw_cells bsegs _ _ _ FRs) as S2. rewrite Hsv in S2. change (Z.of_nat 104) with 104 in S2.
    replace (bv_unsigned sp + -104 + 104) with (bv_unsigned sp) in S2 by lia.
    exact (stk_merge bsegs mm _ _ _ S1 S2 ltac:(lia)). }
  pose proof (Lpop c st mm (owned (Some gh)) sp (wz (bv_unsigned sp + -160)) tp lo s m (owned (Some g)) Henv' Henv0
                ltac:(rewrite Esp; lia) ltac:(rewrite Esp; exact HstkF)) as HenvS.
  clear HstkF.
  pose proof (Lssep _ _ _ _ _ _ _ HenvS) as Hssep.
  pose proof (keep_intro _ Henv') as Kenv'. clear Henv'.
  pose proof (keep_intro _ HenvS) as KenvS. clear HenvS.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (keep_intro _ Hbf') as Kbf. clear Hbf'.
  pose proof (munch_refl [(bv_unsigned sp + -160, bv_unsigned sp)] mm) as MUf.
  pose proof (wmono_refl bsegs mm) as WMf.
  unfold ztcw in FRt.
  (* B: add a2,s1,48; add s7,s1,16; srl s9,s3,3; and a0,s3,7; srl s0,s8,3 *)
  zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 144) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep.
  try rewrite (Z.mod_small (file + 136) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  (* B: sd s2,32(sp); and a1,s2,7; add s9,s9,s4; add a0,a0,3; sd a0,8(sp); sd a2,48(sp); srl s2,a2,3 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 48) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  (* B: add s0,s0,s4; add a1,a1,3; sd a1,0(sp); srl s10,s7,3 *)
  zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 16) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  (* B: add s2,s2,s4; sd s4,16(sp); add s10,s10,s4; sd s11,24(sp) *)
  zstep. zstep.
  try (change (Z_to_le_bytes 8 2147450880) with (le8 (wz 2147450880)); mem_after_store).
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
  unfold keep in Kenv', KenvS, KART, Krel, Kenv0, Kbf.
  (* the stores were in gz_write's own frame *)
  assert (HART2 : ART RT Σc m2).
  { apply (af_frame RT AF Σc mm m2 (bv_unsigned sp + -160) KART); [rewrite Esp0; lia| |exact WMf].
    intros a Ha. apply MUf. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. unfold USTACK_TOP in *; lia. }
  destruct (Lown c st mm m2 (owned (Some gh)) sp tp lo KenvS) as [HenvS2 Hf2].
  { eapply munch_weaken; [| exact MUf]. intros x [Hx1 _]. cbn [outside]. split; [| exact I]. lia. }
  { exact WMf. }
  { assumption. }
  pose proof (Lpush c st m2 m2 (owned (Some gh)) sp (wz (bv_unsigned sp + -160)) tp lo HenvS2 ltac:(rewrite Esp; lia)
                ltac:(apply munch_refl) (wmono_refl bsegs m2) ltac:(assumption)) as Henv2.
  assert (Hk2 : keeps bsegs (fp_of addr (owned (Some gh))) mm m2).
  { apply (disj_all_keeps bsegs _ _ mm m2 MUf WMf). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (Hgzf2 : gzf st m2 file (Some gh)).
  { eapply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri st st mm m2 file gh);
      [| exact Hsr| exact Hk2].
    split; [split; [exact Efile| exact Krel]|]. intros g0 Eg0. inversion Eg0; subst g0.
    split; [exact Hok'| split; [lia| exact Hhi]]. }
  pose proof Hgzf2 as [[_ Hrel2] _].
  pose proof (ubuf_buf c st st mm m2 sp sp Bf len buf HspB ltac:(lia) (Z.le_refl _) Hf2 Kbf) as Hbf2.
  apply evt_done. do 3 eexists. split.
  - unfold zwh. rewrite Z.add_0_r, Z.sub_0_r. do 20 eexists. split; [reflexivity| exact Hfc].
  - split; [exact Hwk|].
    split; [split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hf2 ltac:(lia) (fun x _ => I)))|].
    split; [reflexivity|]. split; [exact FRt|]. split; [exact FRs|].
    split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
    split; [exact Hrel2|]. split; [exact Hok'|]. split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|].
    split; [exact Hbf2|].
    split; [exact HART2|]. split; [assumption|]. split; [exact Hstk|].
    split; [exact Efr|]. split; [exact Esp0|].
    split; [destruct VC as (Ev & Hc0 & Her); split; [exact Ev| split; [exact Hc0|]];
            refine (errno_munch mm m2 _ Her MUf WMf _); cbn [disjoint_from]; split; [| exact I];
            pose proof (zw_errno_lo Σc mm lo KART ltac:(rewrite Esp0; lia)); lia|].
    split; [exact Hcrc| split; [exact Hlvc| exact Hlkc]].
Qed.

(** A copy round's handle before the copy: next_in = in when nothing is pending. *)
Definition zw_g1 (gh : G) : G := if s_ain (g_strm gh) =? 0 then set_src (SrcIn 0) gh else gh.

Lemma zw_siw_tr : forall (g gh gh' : G), ((src_in g -> src_in gh) /\ (size_want g -> size_want gh)) ->
  (src_in gh -> src_in gh') -> g_size gh' = g_size gh -> g_want gh' = g_want gh ->
  (src_in g -> src_in gh') /\ (size_want g -> size_want gh').
Proof using.
  intros g gh gh' [H1 H2] Hs Es Ew. split; [intros H; exact (Hs (H1 H))|].
  intros H. specialize (H2 H). unfold size_want in *. rewrite Es, Ew. exact H2.
Qed.

Lemma zw_g1_want : forall gh : G, g_want (zw_g1 gh) = g_want gh.
Proof using. intros gh. unfold zw_g1. destruct (s_ain (g_strm gh) =? 0); [destruct gh; reflexivity| reflexivity]. Qed.

(** [wr_ok_src] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v. *)
Lemma zw_ok_src : forall (g : G) v, gz_ok g -> gz_ok (set_src v g).
Proof using. intros g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

(** What [in] holds already, and what the round copies of the [left] bytes. *)
Definition zw_have (gh : G) : Z := in_off (zw_g1 gh) + s_ain (g_strm (zw_g1 gh)).
Definition zw_copy (gh : G) (left : Z) : Z := Z.min (g_size (zw_g1 gh) - zw_have gh) left.

(** A copy round, from the loop head (B 0x98970, [d] bytes in) to memcpy's entry: next_in = in when nothing is
    pending, have = next_in + avail_in - in, copy = min(size - have, len - d), memcpy(in + have, buf + d, copy).
    B (UBSan) checks both pointer sums (next_in + avail_in, in + have) against a wrap or a null result, keeps [in]'s
    cell address at 48(sp) (A: s6), the buffer pointer in s5 (A: s4), and state + 136 in s6 from the round on. *)
Lemma zw_cpre : forall (g gh : G) (len file Bf d : Z) (buf : list Z) (Σ0 Σc : rts RT) (sp gp tp : word)
    (sv : list cell) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (v0 v8 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  WIA sp tp sv c s m lo file Bf buf g Σ0 Σc d gh st mm (wtc v0 v8 len file) ->
  g_size gh <> 0 -> 0 <= d < len -> len < 2 ^ 31 -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 ->
  file + GZ_STATE_SIZE <= lo -> lo + 160 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> ubufA cl_frames c sp Bf len ->
  zlen buf = len ->
  evt bsegs
    (fun ms => exists (mm1 : mem) (q : ptr) (a3v : word),
       b_ptr (g_in gh) = Some q /\
       ms = entry_st (wz 0x989f0) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 136) ≫ 3 + 2147450880))
              (wz file) (wz (addr q + zw_have gh)) (wz (Bf + d)) (wz (zw_copy gh (len - d))) a3v a4 a5 a6 a7
              (wz ((file + 48) ≫ 3 + 2147450880)) (wz (file + 144)) s8v (wz (Bf + d)) (wz (file + 136)) (wz (file + 16))
              (wz (zw_copy gh (len - d))) (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 16) ≫ 3 + 2147450880))
              (wz (len - d)) t3 t4 t5 t6 F fc 0x56eec mm1
       /\ bytes_at bsegs mm1 (file + 136) (le8 (wz (addr q + in_off (zw_g1 gh))))
       /\ WIA sp tp sv c s m lo file Bf buf g Σ0 Σc d (zw_g1 gh) st mm1 (wtc v0 v8 len file))
    (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 136) ≫ 3 + 2147450880)) (wz file)
             a0 a1 a2 a3 a4 a5 a6 a7 (wz ((file + 48) ≫ 3 + 2147450880)) (wz (file + 144)) s8v (wz (Bf + d))
             s6v (wz (file + 16)) (wz (file + 136)) (wz ((file + 144) ≫ 3 + 2147450880))
             (wz ((file + 16) ≫ 3 + 2147450880)) (wz (len - d)) t3 t4 t5 t6)
        F (wz 0x98930) fc None mm (seg_rom bsegs)).
Proof using Hlvi Hfkc Hfkz Hfki fk_of AF Hkeptf Hzri Hzrd Hlaws client.
  intros g gh len file Bf d buf Σ0 Σc sp gp tp sv c s st m mm lo v0 v8 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8v s6v t3
         t4 t5 t6 F fc HZ Hsz Hd Hlen Hnz Hhi Hsep Hlo Hsp63 HspB Ebl.
  pose proof HZ as (Hwk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & Hbf' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs. unfold wtc in FRt.
  pose proof Hfields as Hfields0.
  destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F1 Hsz) as (pin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)) by (rewrite Efile; inversion Hlive; assumption).
  assert (Hb40 : 0 <= (file + 40) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb48 : 0 <= (file + 48) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb128 : 0 <= (file + 136) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb136 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136. clear SH136.
  assert (Hain31 : 0 <= s_ain (g_strm gh) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|Ha]; [lia|].
    destruct (Hsr Ha) as [off Eoff]. pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
    specialize (Hrr Hsz Ha). unfold in_off in Hrr. rewrite Eoff in Hrr. lia. }
  (* lb a0,0(s10); bnez a0: avail_in's check; lwu a0,0(s4); bnez a0 *)
  zstep. zstep. first [if_lit | br K1].
  zstep. rewrite zx32_wzA by lia. zstep.
  match goal with |- evt _ ?P _ => set (PR := P) end.
  (* both arms meet at 0x88f7c: avail_in in a0, next_in at in + its offset *)
  assert (JN : forall (mm1 : mem) (a1v : word),
      WIA sp tp sv c s m lo file Bf buf g Σ0 Σc d (zw_g1 gh) st mm1 (wtc v0 v8 len file) ->
      s_src (g_strm (zw_g1 gh)) = SrcIn (in_off (zw_g1 gh)) -> 0 <= in_off (zw_g1 gh) ->
      in_off (zw_g1 gh) + s_ain (g_strm (zw_g1 gh)) <= g_size gh ->
      bytes_at bsegs mm1 (file + 136) (le8 (wz (inp + in_off (zw_g1 gh)))) ->
      evt bsegs PR
        (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 136) ≫ 3 + 2147450880)) (wz file)
                 (wz (s_ain (g_strm gh))) a1v a2 a3 a4 a5 a6 a7 (wz ((file + 48) ≫ 3 + 2147450880)) (wz (file + 144))
                 s8v (wz (Bf + d)) s6v (wz (file + 16)) (wz (file + 136)) (wz ((file + 144) ≫ 3 + 2147450880))
                 (wz ((file + 16) ≫ 3 + 2147450880)) (wz (len - d)) t3 t4 t5 t6)
            F (wz 0x9895c) fc None mm1 (seg_rom bsegs))).
  { intros mm1 a1v HW1 Esrc1 Hoff1 Hroom1 Hni1. subst PR.
    assert (Ea_1 : s_ain (g_strm (zw_g1 gh)) = s_ain (g_strm gh))
      by (unfold zw_g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
    assert (Esz1 : g_size (zw_g1 gh) = g_size gh) by (unfold zw_g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
    pose proof HW1 as (_ & _ & _ & _ & FRt1 & _ & _ & _ & _ & Hrel1 & _ & _ & _ & _ & _ & HART1 & _).
    unfold wtc in FRt1.
    pose proof Hrel1 as Hrel1'.
    destruct Hrel1' as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1
                        & ao1 & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    unfold gz_head in Hhead1. unfold GZ_OFF_STRM, zs_head in Hzs1.
    assert (Einp1 : inp1 = inp).
    { destruct Hfields1 as (G1 & _). destruct (G1 ltac:(rewrite Esz1; exact Hsz)) as (p & Epp & Ei).
      unfold zw_g1 in Epp. destruct (s_ain (g_strm gh) =? 0); cbn in Epp; rewrite Epin in Epp; inversion Epp; subst p;
        rewrite Ei, Einp; reflexivity. }
    subst inp1.
    pose proof (af_acc_live RT AF Σc mm1 _ _ HART1 Hin) as (_ & Hacc1). unfold GZ_STATE_SIZE in Hacc1.
    pose proof (acc_zero_byte mm1 _ _ (file + 40) Hacc1 ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (file + 40) 8 ltac:(lia)); lia) ltac:(lia)) as SH40.
    pose proof (acc_zero_byte mm1 _ _ (file + 48) Hacc1 ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (file + 48) 8 ltac:(lia)); lia) ltac:(lia)) as SH48.
    pose proof (acc_zero_byte mm1 _ _ (file + 136) Hacc1 ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (file + 136) 8 ltac:(lia)); lia) ltac:(lia)) as SH128.
    clear Hacc1.
    pose proof (bytes_at_ov_read bsegs mm1 _ _ 0 1 SH40 ltac:(cbn; lia)) as RD40.
    rewrite Z.add_0_r in RD40. cbn [firstn skipn] in RD40. clear SH40.
    pose proof (bytes_at_ov_read bsegs mm1 _ _ 0 1 SH48 ltac:(cbn; lia)) as RD48.
    rewrite Z.add_0_r in RD48. cbn [firstn skipn] in RD48. clear SH48.
    pose proof (bytes_at_ov_read bsegs mm1 _ _ 0 1 SH128 ltac:(cbn; lia)) as RD128.
    rewrite Z.add_0_r in RD128. cbn [firstn skipn] in RD128. clear SH128.
    (* next_in's cell holds in + offset *)
    assert (Eni1 : wz ni1 = wz (inp + in_off (zw_g1 gh))).
    { apply (le8_bytes_uniqueA mm1 (file + 136)); [| exact Hni1].
      pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs1) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. exact (proj1 Hb). }
    rewrite Eni1 in Hzs1.
    assert (Hinp : 0 < inp /\ inp + 2 * g_size gh < 2 ^ 63).
    { pose proof Hrng as R. unfold gz_fp, gz_allocs, fp_of in R. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in R.
      cbn [map fst snd] in R. apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
      rewrite <- Einp, Hdl in R. lia. }
    assert (Hhv : 0 <= zw_have gh <= g_size gh) by (unfold zw_have; rewrite Ea_1; lia).
    assert (Ehv : inp + in_off (zw_g1 gh) + s_ain (g_strm gh) = inp + zw_have gh) by (unfold zw_have; rewrite Ea_1; lia).
    (* B: lbu a1,0(s0); bnez: next_in's check *)
    zstep. zstep. first [if_lit | br K2].
    (* B: ld a1,0(s8); add a0,a1,a0: next_in + avail_in *)
    zstep. zstep.
    try rewrite (Z.mod_small (inp + in_off (zw_g1 gh)) 18446744073709551616) by lia.
    try rewrite Ehv.
    (* B (UBSan): bltu a0,a1; snez a1,a1; seqz a2,a0; xor a1,a1,a2; beqz a1 (next_in + avail_in wraps or is null:
       the trap) *)
    zstep. brf Kp1; [utrap_close Kp1 | ]. zstep. zstep. zstep. zstep. brf Kp2; [utrap_close Kp2 | ].
    (* B: lbu a1,0(s2); bnez: in's check *)
    zstep. zstep. first [if_lit | br K3].
    (* B: ld a1,48(sp); ld a2,0(a1): in; sub a1,a0,a2: have *)
    zstep. zstep. zstep.
    try rewrite (Z.mod_small inp 18446744073709551616) by lia.
    try rewrite (Z.mod_small (inp + zw_have gh) 18446744073709551616) by lia.
    try replace (inp + zw_have gh + - inp) with (zw_have gh) by lia.
    try replace (inp + zw_have gh - inp) with (zw_have gh) by lia.
    (* B: sll a0,a1,32; srl a0,a0,32; add a0,a0,a2: in + have *)
    zstep. zstep. try rewrite (Z.mod_small (zw_have gh) 18446744073709551616) by lia.
    try rewrite (Z.mod_small (zw_have gh) 4294967296) by lia.
    zstep.
    try replace (zw_have gh + inp) with (inp + zw_have gh) by lia.
    (* B (UBSan): bltu a0,a2; snez a2,a2; seqz a3,a0; xor a2,a2,a3; beqz a2 (in + have wraps or is null: the trap) *)
    zstep. brf Kp3; [utrap_close Kp3 | ]. zstep. zstep. zstep. zstep. brf Kp4; [utrap_close Kp4 | ].
    (* B: mv s6,s8; ld a2,40(sp); lb a2,0(a2); bnez a2: size's check *)
    zstep. zstep. zstep. zstep. first [if_lit | br K4].
    (* B: ld a2,32(sp); lw a2,0(a2); subw a2,a2,a1: size - have *)
    zstep. zstep. rewrite Esz1, sx32_wz by lia.
    zstep. try rewrite (Z.mod_small (zw_have gh) 18446744073709551616) by lia.
    try rewrite (swrap32_idA (g_size gh - zw_have gh)) by lia.
    (* B: sll a1,a2,32; srl a1,a1,32 *)
    zstep. zstep. try rewrite (Z.mod_small (g_size gh - zw_have gh) 18446744073709551616) by lia.
    try rewrite (Z.mod_small (g_size gh - zw_have gh) 4294967296) by lia.
    (* B: mv s8,s11; bltu s11,a1: copy = min(size - have, len - d), both arms meet at 0x98a24 *)
    zstep. zstep. brf Kc.
    - assert (Ecp : zw_copy gh (len - d) = len - d).
      { unfold zw_copy. rewrite Esz1. apply Z.min_r. try rewrite !unsigned_lit in Kc by lia. lia. }
      (* B: mv a1,s5; mv a2,s8; jal __asan_memcpy *)
      zstep. zstep. zstep.
      apply evt_done. rewrite Ecp. exists mm1, pin. eexists. split; [exact Epin|].
      split; [rewrite <- Einp; reflexivity|]. split; [rewrite <- Einp; exact Hni1| exact HW1].
    - assert (Ecp : zw_copy gh (len - d) = g_size gh - zw_have gh).
      { unfold zw_copy. rewrite Esz1. apply Z.min_l. try rewrite !unsigned_lit in Kc by lia. lia. }
      (* B: mv s8,a1; mv a1,s5; mv a2,s8; jal __asan_memcpy *)
      zstep. zstep. zstep. zstep.
      apply evt_done. rewrite Ecp. exists mm1, pin. eexists. split; [exact Epin|].
      split; [rewrite <- Einp; reflexivity|]. split; [rewrite <- Einp; exact Hni1| exact HW1]. }
  brf Ka.
  - (* something pending: next_in at in + its offset *)
    assert (Ha : s_ain (g_strm gh) <> 0) by (first [exact Ka| intro E; apply Ka; rewrite E; reflexivity| lia]).
    assert (Eg1 : zw_g1 gh = gh) by (unfold zw_g1; rewrite (proj2 (Z.eqb_neq _ _) Ha); reflexivity).
    destruct (Hsr Ha) as [off Eoff].
    pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
    specialize (F7 Ha). rewrite Eoff in F7.
    apply (JN mm a1); rewrite ?Eg1.
    + exact HZ.
    + unfold in_off. rewrite Eoff. reflexivity.
    + unfold in_off. rewrite Eoff. lia.
    + exact (Hrr Hsz Ha).
    + unfold in_off. rewrite Eoff, <- F7.
      pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. exact (proj1 Hb).
  - (* nothing pending: next_in = in *)
    assert (Ha0 : s_ain (g_strm gh) = 0) by (first [exact Ka| apply (mod64_int_eq_l _ 0 Ka); lia| lia]).
    assert (Eg1 : zw_g1 gh = set_src (SrcIn 0) gh) by (unfold zw_g1; rewrite Ha0; reflexivity).
    pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
    pose proof (acc_zero_byte mm _ _ (file + 48) Hacc ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (file + 48) 8 ltac:(lia)); lia) ltac:(lia)) as SH48.
    pose proof (acc_zero_byte mm _ _ (file + 136) Hacc ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (file + 136) 8 ltac:(lia)); lia) ltac:(lia)) as SH128.
    clear Hacc.
    pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH48 ltac:(cbn; lia)) as RD48.
    rewrite Z.add_0_r in RD48. cbn [firstn skipn] in RD48. clear SH48.
    pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH128 ltac:(cbn; lia)) as RD128.
    rewrite Z.add_0_r in RD128. cbn [firstn skipn] in RD128. clear SH128.
    pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
    pose proof (keep_intro _ Hfr') as Kfr. clear Hfr'.
    pose proof (keep_intro _ Hfields0) as Kfields. clear Hfields0.
    pose proof (keep_intro _ Hmem) as Kmem.
    pose proof (keep_intro _ Hz) as Kz. clear Hz.
    pose proof (keep_intro _ HART) as KART. clear HART.
    pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
    pose proof (keep_intro _ Hbf') as Kbf. clear Hbf'.
    pose proof (keep_intro _ HZ) as KZ. clear HZ.
    pose proof Hmem as Hm. destruct Hm as (Hinb & _). specialize (Hinb Hsz). clear Hmem.
    pose proof (keep_intro _ Hinb) as KHin. clear Hinb.
    pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl bsegs mm) as WMs.
    assert (Hsep' : file + 248 <= bv_unsigned sp + -160) by (unfold GZ_STATE_SIZE in Hsep; lia).
    (* B: lbu a1,0(s2); bnez; lbu a1,0(s0); bnez: in's and next_in's checks; ld a1,48(sp); ld a1,0(a1); sd a1,0(s8)
       (A: ld a1,0(s6) with in's cell address in s6) *)
    zstep. zstep. first [if_lit | br K2].
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m1 end.
    unfold keep in Kenv, Kfr, Kfields, Kmem, Kz, KART, Krel, Kbf, KHin, KZ.
    assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
    { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
    assert (Hin1 : u8arr bsegs m1 inp (gz_bytes (b_data (g_in gh)))).
    { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl. lia. }
    assert (Hrel1 : gz_relA m1 file (set_src (SrcIn 0) gh)).
    { rewrite Efile.
      eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
               mm m1 gh (set_src (SrcIn 0) gh) nxt inp outp start skip ni inp no ti to how eof past rst ao pad0
               pad1 p1 p2 nxt start skip no how eof past rst ao).
      - exact Hsz.
      - exact Kfields.
      - exact Kmem.
      - rewrite <- Efile. exact Kz.
      - exact Hdisj.
      - exact Hrng.
      - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
        eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        rewrite <- Efile in Hx. split; [lia| exact I].
      - rewrite <- Efile. exact Hhead.
      - rewrite <- Efile. exact Hzs.
      - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj (proj1 F8) _)))))))).
        + intros E. exfalso. exact (E Ha0).
        + intros _. split.
          * intros _. cbn. left. split; [lia|]. split; [lia|]. unfold zlen. lia.
          * intros E. exfalso. exact (Hsz E).
      - exact Hin1.
      - intros E. exfalso. exact (E Ha0).
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity. }
    pose proof (art_live_store RT AF Σc mm m1 file GZ_STATE_SIZE file (file + 184) KART Hin ltac:(lia)
                  ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART1.
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some gh))))
      by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st mm m1 _ (wz (bv_unsigned sp + -160)) tp lo Kenv) as [Henv2 Hf2].
    { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WMs. }
    { assumption. }
    assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160).
    { apply unsigned_lit. pose proof Hstk as (Hlo0 & _ & _). lia. }
    apply (JN m1 (wz inp)); rewrite ?Eg1.
    + split.
      { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eu|].
        split; [intros E; exfalso; exact (E Ha0)|].
        split; [intros _ E; exfalso; exact (E Ha0)|].
        split; [intros _ E; exfalso; exact (E Ha0)|].
        split; [eapply zw_szk; [exact Hszw| reflexivity| reflexivity| apply Z.le_refl]| exact (zw_siw_src _ _ _ Hsiw)]. }
      split; [split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf2 ltac:(rewrite Esp; lia) (fun x _ => I)))|].
      split; [exact Htcs|]. split; [exact FRt|]. split; [exact FRs|].
      split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
      split; [exact Hrel1|]. split; [exact (zw_ok_src gh _ Hok')|].
      split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|].
      split; [exact (ubuf_buf c st st mm m1 sp _ Bf len buf HspB ltac:(lia) ltac:(rewrite Esp; lia) Hf2 Kbf)|].
      split; [exact HART1|]. split; [assumption|]. split; [exact Hstk|].
      split; [exact Efr|]. split; [exact Esp0|]. split; [zw_vc_far MUs WMs|].
      split; [exact Hcrc| split; [exact Hlvc| exact Hlkc]].
    + reflexivity.
    + cbn. lia.
    + cbn. lia.
    + replace (inp + in_off (set_src (SrcIn 0) gh)) with inp by (cbn; lia).
      pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
      apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

(** [wr_ok_cp] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v. *)
Lemma zw_ok_cp : forall (g : G) l a p, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> 0 <= a < 2 ^ 32 ->
  - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p (set_ain a (set_inb l g))).
Proof using. intros g l a p H Hl Ha Hp. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. rewrite Hl. intuition lia. Qed.

(** A copy round's handle after the copy: [buf]'s next bytes in [in] after what is there, avail_in and x.pos moved. *)
Definition zw_g2 (gh : G) (bufd : list Z) (left : Z) : G :=
  set_pos (x_pos (g_x (zw_g1 gh)) + zw_copy gh left)
    (set_ain (s_ain (g_strm (zw_g1 gh)) + zw_copy gh left)
       (set_inb (lput (b_data (g_in (zw_g1 gh))) (zw_have gh) (lsub bufd 0 (zw_copy gh left))) (zw_g1 gh))).

(** A copy round of the model, unfolded once in these names. *)
(* 1.4: no [zw_wbuf_S] here (its 1.3.1 statement is ill-typed at 1.4); the round is walked afresh *)
Lemma zw_wbuf_S : forall n (gh : G) (bufd : list Z) (left : Z),
  gz_wbuf_loop gops gfuel (S n) gh bufd left =
  gbind gops (if negb (left - zw_copy gh left =? 0) then gz_comp gops gfuel (zw_g2 gh bufd left) Z_NO_FLUSH
              else gret gops (zw_g2 gh bufd left, 0))
    (fun x => let '(g3, r) := x in
              if r =? -1 then gret gops (g3, Some (left - zw_copy gh left))
              else if left - zw_copy gh left =? 0 then gret gops (g3, None)
              else gz_wbuf_loop gops gfuel n g3 (skipn (Z.to_nat (zw_copy gh left)) bufd) (left - zw_copy gh left)).
Proof using gbind_mbind gret_mret.
  intros n gh bufd left.
  change (gz_wbuf_loop gops gfuel (S n) gh bufd left) with
    (if left - zw_copy gh left =? 0 then gret gops (zw_g2 gh bufd left, None)
     else gbind gops (gz_comp gops gfuel (zw_g2 gh bufd left) Z_NO_FLUSH)
       (fun x => let '(g3, r) := x in
                 if r =? -1 then gret gops (g3, Some (left - zw_copy gh left))
                 else gz_wbuf_loop gops gfuel n g3 (skipn (Z.to_nat (zw_copy gh left)) bufd) (left - zw_copy gh left))).
  destruct (left - zw_copy gh left =? 0) eqn:E.
  - cbn [negb]. rewrite gbind_mbind, (gret_mret _ (zw_g2 gh bufd left, 0)). reflexivity.
  - cbn [negb]. f_equal.
Qed.

(** A copy round, from memcpy's return (B 0x98a30): avail_in + copy, x.pos + copy, each behind its check (B, UBSan:
    x.pos + copy against a signed overflow, buf + copy against a wrap or a null result); then [len] to the epilogue
    when all of [buf] is in, or gz_comp(state, Z_NO_FLUSH) when [in] is full.  B: buf + d in s5, buf + d + copy in
    s4 at the call (s5 takes it after the call). *)
Lemma zw_cpost : forall (g gh : G) (len file Bf d : Z) (buf : list Z) (Σ0 Σc Σ2 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m mm m1 : mem) (lo : Z)
    (v0 v8 : word) (q : ptr) (u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s4v u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> gz_used g + len <= POS_MAX ->
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc d (zw_g1 gh) st mm
    (wtc v0 v8 len file) ->
  g_size gh <> 0 -> 0 <= d < len -> len < 2 ^ 31 -> zlen buf = len -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 ->
  file + GZ_STATE_SIZE <= lo -> lo + 160 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo -> bv_unsigned sp + 16 <= USTACK_TOP -> ubufA cl_frames c sp Bf len ->
  0 < Bf -> Bf + len < 2 ^ 63 ->
  b_ptr (g_in gh) = Some q -> bytes_at bsegs mm (file + 136) (le8 (wz (addr q + in_off (zw_g1 gh)))) ->
  env c st m1 (owned (Some (zw_g1 gh))) (wz (bv_unsigned sp + -160)) tp lo ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ2)) (owned (Some (zw_g1 gh))) ->
  incl (cl_live c) (rt_live RT Σ2) -> incl (cl_frames c) (rt_frames RT Σ2) ->
  (length (rt_live RT Σ2) <= length (cl_live c) + length (owned (Some (zw_g1 gh))))%nat ->
  frame c st st mm m1 (wz (bv_unsigned sp + -160)) [] ->
  keeps bsegs ((addr q, addr q + zw_have gh)
                 :: (addr q + zw_have gh + zw_copy gh (len - d), addr q + zlen (b_data (g_in (zw_g1 gh))))
                 :: fp_of addr ([(g_self (zw_g1 gh), GZ_STATE_SIZE)] ++ zf_rest dblocks iblocks (zw_g1 gh))) mm m1 ->
  u8arr bsegs m1 (addr q + zw_have gh) (gz_bytes (lsub (skipn (Z.to_nat d) buf) 0 (zw_copy gh (len - d)))) ->
  ART RT Σ2 m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (bv_unsigned sp + -160) ->
  rt_frames RT Σ2 = rt_frames RT Σc -> rt_sp0 RT Σ2 = rt_sp0 RT Σc -> rt_vsh RT Σ2 = rt_vsh RT Σc ->
  rt_credit RT Σc <= rt_credit RT Σ2 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σc))%nat ->
  live_keep addr (rt_live RT Σc) (rt_live RT Σ2) (owned (Some (zw_g1 gh))) (owned (Some (zw_g1 gh))) ->
  errno_cellA m1 -> frm0 fc ->
  evt bsegs
    (fun ms =>
       (len - d - zw_copy gh (len - d) = 0
        /\ zw_post Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file
             (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d), len) st ms)
       \/ (len - d - zw_copy gh (len - d) <> 0
           /\ exists (m3 : mem) (w0 w1 w2 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word) (F3 : bvmap 5 word) (fc3 : bv 32),
                ms = entry_st (wz 0x98a58) (wz (bv_unsigned sp + -160)) gp tp w0 w1 w2
                       (wz ((file + 136) ≫ 3 + 2147450880)) (wz file) (wz file) (wz 0) e2 e3 e4 e5 e6 e7
                       (wz ((file + 48) ≫ 3 + 2147450880)) (wz (file + 144))
                       (wz (Bf + (d + zw_copy gh (len - d)))) (wz (Bf + d)) (wz (file + 136)) (wz (file + 16)) (wz (zw_copy gh (len - d)))
                       (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 16) ≫ 3 + 2147450880))
                       (wz (len - (d + zw_copy gh (len - d)))) w3 w4 w5 w6 F3 fc3 0x9a984 m3
                /\ frm0 fc3
                /\ WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σ2
                     (d + zw_copy gh (len - d)) (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)) st m3
                     (wtc v0 v8 len file)))
    (MS (mkR (wz 0x989f0) (wz (bv_unsigned sp + -160)) gp tp u0 u1 u2 (wz ((file + 136) ≫ 3 + 2147450880)) (wz file)
             b0 b1 b2 b3 b4 b5 b6 b7 (wz ((file + 48) ≫ 3 + 2147450880)) (wz (file + 144)) s4v (wz (Bf + d)) (wz (file + 136))
             (wz (file + 16)) (wz (zw_copy gh (len - d))) (wz ((file + 144) ≫ 3 + 2147450880))
             (wz ((file + 16) ≫ 3 + 2147450880)) (wz (len - d)) u3 u4 u5 u6)
        F (ret_pc (wz 0x989f0)) fc None m1 (seg_rom bsegs)).
Proof using HKC HC Hlvi Hfkc Hfkz Hfki fk_of AF Hkeptf Hzri Hzrd Hlaws client.
  intros g gh len file Bf d buf Σ0 Σc Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm m1 lo v0 v8 q
         u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s4v u3 u4 u5 u6 F fc Henv0 Hmode Hroom HZ Hsz Hd Hlen Ebl Hnz Hhi Hsep Hlo Hsp63
         Hsp0 Htop HspB HB0 HB1 Eq Hni Henv1 Hlive1 Hcl1 Hcf1 Hbd1 Hfr1 Hkp1 Hcp1 HART1 Hmi1 Hstk1 Efr2 Esp02 Evsh2 Hcr2
         Hlv2 Hlk2 Herr1 Hfc.
  pose proof HZ as (Hwk & (_ & Htp & _) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh'
                    & Hmsg' & Houtk' & Hbf' & _ & _ & _ & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  assert (Esz1 : g_size (zw_g1 gh) = g_size gh) by (unfold zw_g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
  assert (Ein1 : g_in (zw_g1 gh) = g_in gh) by (unfold zw_g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
  assert (Eself1 : g_self (zw_g1 gh) = g_self gh) by (unfold zw_g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs. unfold wtc in FRt.
  pose proof Hfields as Hfields0.
  destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F1 ltac:(rewrite Esz1; exact Hsz)) as (pin & Epin & Einp).
  rewrite Ein1, Eq in Epin. injection Epin as Epin. subst pin.
  assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh)
    by (rewrite <- Ein1, (Hinlen ltac:(rewrite Esz1; exact Hsz)), Esz1, Emode'; reflexivity).
  set (g1 := zw_g1 gh) in *.
  set (have := zw_have gh) in *.
  set (copy := zw_copy gh (len - d)) in *.
  set (bs := lsub (skipn (Z.to_nat d) buf) 0 copy) in *.
  set (data := b_data (g_in g1)) in *.
  assert (Edata : zlen data = 2 * g_size gh) by (unfold data; rewrite Ein1; exact Hdl).
  (* next_in's cell holds in + offset *)
  assert (Eni : wz ni = wz (inp + in_off g1)).
  { apply (le8_bytes_uniqueA mm (file + 136)); [| rewrite Einp; exact Hni].
    pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. exact (proj1 Hb). }
  rewrite Eni in Hzs.
  assert (Hoff0 : s_ain (g_strm g1) = 0 -> in_off g1 = 0).
  { intros E0. unfold g1, zw_g1 in E0 |- *. destruct (s_ain (g_strm gh) =? 0) eqn:Ea; [reflexivity|].
    apply Z.eqb_neq in Ea. exfalso. exact (Ea E0). }
  assert (Esrc1 : s_src (g_strm g1) = SrcIn (in_off g1)).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|E0].
    - unfold g1, zw_g1 in E0 |- *. destruct (s_ain (g_strm gh) =? 0) eqn:Ea; [reflexivity|].
      apply Z.eqb_neq in Ea. exfalso. exact (Ea E0).
    - destruct (Hsr E0) as [o Eo]. unfold in_off. rewrite Eo. reflexivity. }
  assert (Hain1 : 0 <= s_ain (g_strm g1)) by lia.
  assert (Hoff1 : 0 <= in_off g1).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|E0]; [rewrite (Hoff0 E0); lia|].
    pose proof Hmem as (_ & _ & Hus & _). specialize (Hus E0). rewrite Esrc1 in Hus. lia. }
  assert (Hhv : 0 <= have <= g_size gh).
  { unfold have, zw_have. fold g1. destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|E0].
    - rewrite (Hoff0 E0), E0. lia.
    - specialize (Hrr ltac:(rewrite Esz1; exact Hsz) E0). rewrite Esz1 in Hrr. lia. }
  assert (Hcp : 0 <= copy <= len - d /\ copy <= g_size gh - have).
  { unfold copy, zw_copy. fold g1 have. rewrite Esz1.
    destruct (Z.min_spec (g_size gh - have) (len - d)) as [[E1 E2]|[E1 E2]]; rewrite E2; lia. }
  assert (Hain31 : s_ain (g_strm g1) + copy <= g_size gh).
  { unfold have, zw_have in Hcp. fold g1 in Hcp. lia. }
  assert (Ebs : zlen bs = copy).
  { unfold bs, lsub, zlen. rewrite length_firstn, !length_skipn. change (Z.to_nat 0) with 0%nat.
    pose proof Ebl as Ebl'. unfold zlen in Ebl'. lia. }
  assert (Hxu : x_pos (g_x g1) <= gz_used g + d).
  { pose proof Eu as E. unfold gz_used in E at 1. destruct (g_seek g1 =? 0); lia. }
  pose proof Hstk1 as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  (* what memcpy kept: the state block, [in] around the copy, gz_write's frame, the caller's buffer *)
  assert (Hblk1 : agree_on mm m1 file GZ_STATE_SIZE).
  { eapply keeps_agree_iv; [exact Hkp1| right; right; left; reflexivity| cbn [fst snd]; rewrite <- Efile; lia|].
    cbn [fst snd]. rewrite <- Efile. lia. }
  pose proof (rw_cells_agree bsegs mm m1 _ _ Hhead
                ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hhead1.
  pose proof (rw_cells_agree bsegs mm m1 _ _ Hzs
                ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hzs1.
  assert (FRt1 : rw_cells bsegs m1 (bv_unsigned sp + -160) [C8 v0; C8 v8; C8 (wz 2147450880); C8 (wz len);
                                                              C8 (wz (file + 40));
                                                              C8 (wz ((file + 40) ≫ 3 + 2147450880));
                                                              C8 (wz (file + 48))]).
  { apply (rw_cells_agree bsegs mm m1 _ _ FRt). intros x Hx. eapply Labove; [exact Hfr1| rewrite Esp; lia| exact I]. }
  assert (FRs1 : rw_cells bsegs m1 (bv_unsigned sp + -104) (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply (rw_cells_agree bsegs mm m1 _ _ FRs). intros x Hx. eapply Labove; [exact Hfr1| rewrite Esp; lia| exact I]. }
  pose proof (ubuf_buf c st st mm m1 sp _ Bf len buf HspB ltac:(lia) ltac:(rewrite Esp; lia) Hfr1 Hbf') as Hbf1.
  pose proof Hmem as Hm. destruct Hm as (Hinm & _). specialize (Hinm ltac:(rewrite Esz1; exact Hsz)). fold data in Hinm.
  rewrite <- (firstn_skipn (Z.to_nat have) data) in Hinm.
  unfold gz_bytes in Hinm. rewrite map_app in Hinm. apply u8arr_appA in Hinm. destruct Hinm as [HinA HinR].
  rewrite length_map, length_firstn in HinR.
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat have) (length data))) with (inp + have) in HinR
    by (unfold zlen in Edata; lia).
  rewrite <- (firstn_skipn (Z.to_nat copy) (skipn (Z.to_nat have) data)) in HinR.
  rewrite map_app in HinR. apply u8arr_appA in HinR. destruct HinR as [_ HinC].
  rewrite length_map, length_firstn, length_skipn in HinC.
  replace (inp + have + Z.of_nat (Init.Nat.min (Z.to_nat copy) (length data - Z.to_nat have)))
    with (inp + have + copy) in HinC by (unfold zlen in Edata; lia).
  assert (Hin1 : u8arr bsegs m1 inp (gz_bytes (lput data have bs))).
  { assert (Elp : lput data have bs
                  = firstn (Z.to_nat have) data ++ bs ++ skipn (Z.to_nat copy) (skipn (Z.to_nat have) data)).
    { unfold lput. f_equal. f_equal. rewrite skipn_skipn. f_equal. unfold zlen in Ebs. lia. }
    rewrite Elp. unfold gz_bytes. rewrite !map_app.
    apply (proj2 (u8arr_appA _ _ _ _)). split.
    - apply (u8arr_agree bsegs mm m1 _ _ HinA).
      eapply keeps_agree_iv; [exact Hkp1| left; reflexivity| rewrite <- Einp; lia|].
      rewrite length_map, length_firstn. unfold zlen in Edata. rewrite <- Einp. lia.
    - rewrite length_map, length_firstn.
      replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat have) (length data))) with (inp + have)
        by (unfold zlen in Edata; lia).
      apply (proj2 (u8arr_appA _ _ _ _)). split.
      + rewrite Einp. exact Hcp1.
      + rewrite length_map. change (Z.of_nat (length bs)) with (zlen bs). rewrite Ebs.
        apply (u8arr_agree bsegs mm m1 _ _ HinC).
        eapply keeps_agree_iv; [exact Hkp1| right; left; reflexivity| rewrite <- Einp; lia|].
        rewrite length_map, !length_skipn. fold data. unfold zlen in Edata |- *. rewrite <- Einp. lia. }
  clear Hhead Hzs FRt FRs HinA HinC Hcp1.
  assert (Elen0 : zlen (lput data have bs) = zlen data) by (apply lput_lenA; [lia| rewrite Ebs; lia]).
  (* the stores: avail_in + copy, x.pos + copy *)
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ2)) by (rewrite Efile; inversion Hlive1; assumption).
  assert (Hb16 : 0 <= (file + 16) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb136 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σ2 m1 _ _ HART1 Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte m1 _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136. clear SH136.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ Hfr1) as Kfr1. clear Hfr1.
  pose proof (keep_intro _ Hfr') as Kfr'. clear Hfr'.
  pose proof (keep_intro _ HART1) as KART1. clear HART1.
  pose proof (keep_intro _ Hkp1) as Kkp1. clear Hkp1.
  pose proof (keep_intro _ Hin1) as KHin1. clear Hin1.
  pose proof (keep_intro _ Hmem) as Kmem. clear Hmem.
  pose proof (keep_intro _ Hz) as Kz. clear Hz.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (keep_intro _ Hbf1) as Kbf1. clear Hbf1 Hbf'.
  pose proof (munch_refl [(file, file + 184)] m1) as MUs. pose proof (wmono_refl bsegs m1) as WMs.
  assert (Hsep' : file + 248 <= bv_unsigned sp + -160) by (unfold GZ_STATE_SIZE in Hsep; lia).
  replace (ret_pc (wz 0x989f0)) with (wz 0x989f0) by (apply bv_eq; vm_compute; reflexivity).
  (* lb a0,0(s9); bnez a0: avail_in's check *)
  zstep. zstep. first [if_lit | br K1].
  (* lw a0,0(s3); add a0,a0,s8; sw a0,0(s3): avail_in + copy *)
  zstep. rewrite sx32_wz by lia. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
  unfold keep in KART1.
  pose proof (art_live_store RT AF Σ2 m1 m2 file GZ_STATE_SIZE file (file + 184) KART1 Hin ltac:(lia)
                ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART2.
  pose proof (keep_intro _ KART1) as KART1'. clear KART1.
  pose proof (af_acc_live RT AF Σ2 m2 _ _ HART2 Hin) as (_ & Hacc2). unfold GZ_STATE_SIZE in Hacc2.
  pose proof (acc_zero_byte m2 _ _ (file + 16) Hacc2 ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 16) 8 ltac:(lia)); lia) ltac:(lia)) as SH16.
  clear Hacc2 HART2.
  pose proof (bytes_at_ov_read bsegs m2 _ _ 0 1 SH16 ltac:(cbn; lia)) as RD16.
  rewrite Z.add_0_r in RD16. cbn [firstn skipn] in RD16. clear SH16.
  (* B: lbu a0,0(s10); bnez a0: x.pos's check; ld a1,0(s7); add a0,a1,s8 *)
  zstep. zstep. first [if_lit | br K2].
  zstep. zstep.
  (* B (UBSan): slt a1,a0,a1; slti a2,s8,0; bne a2,a1 (x.pos + copy overflows: the trap) *)
  assert (Hpk : - POS_MAX <= x_pos (g_x g1) + copy <= POS_MAX) by lia.
  assert (Hpk0 : - POS_MAX <= x_pos (g_x g1) <= POS_MAX) by lia.
  unfold POS_MAX in Hpk, Hpk0.
  zstep. zstep. zstep. brf Kv1; [utrap_close Kv1 | ].
  (* B: lbu a1,0(s10); bnez a1 (x.pos's shadow again) *)
  zstep. zstep. first [if_lit | br K5].
  (* B: add s4,s5,s8; sd a0,0(s7): x.pos + copy *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
  (* B (UBSan): bltu s4,s5; snez a0,s5; seqz a1,s4; xor a0,a0,a1; beqz a0 (buf + d + copy wraps or is null: the
     trap); sub s11,s11,s8 *)
  zstep. brf Kp1; [utrap_close Kp1 | ]. zstep. zstep. zstep. zstep. brf Kp2; [exfalso; slt_norm Kp2; rewrite ?lxor_00, ?lxor_01, ?lxor_10, ?lxor_11 in Kp2; lia | ].
  zstep.
  unfold keep in Kenv1, Kfr1, Kfr', KART1', Kkp1, KHin1, Kmem, Kz, Krel, Kenv0, Kbf1.
  try replace (copy + x_pos (g_x g1)) with (x_pos (g_x g1) + copy) in Hhead1 by lia.
  set (g2 := zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)).
  assert (Elen : zlen (b_data (g_in g2)) = zlen data) by exact Elen0.
  assert (Hsep_in1 : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
  { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D.
    rewrite (zf_owned_split _ _ g1 q ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Eq)) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. fold data in D1. rewrite Edata in D1. lia. }
  assert (Hin3 : u8arr bsegs m3 inp (gz_bytes (lput data have bs))).
  { eapply u8arr_transport; [exact KHin1| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
    split; [| exact I]. unfold zlen in Elen0, Edata. clear - Hsep_in1 Elen0 Edata; lia. }
  assert (Hrel3 : gz_relA m3 file g2).
  { rewrite Efile.
    eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m3 g1 g2 nxt inp outp start skip ni (inp + in_off g1) no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    - rewrite Esz1. exact Hsz.
    - exact Hfields0.
    - exact Kmem.
    - rewrite <- Efile. exact Kz.
    - exact Hdisj.
    - exact Hrng.
    - apply (keeps_trans bsegs _ mm m1 m3).
      + eapply keeps_sub; [exact Kkp1|]. apply not_outside_sub. apply Forall_cons.
        * exists (addr (g_self g1), addr (g_self g1) + GZ_STATE_SIZE). split; [right; right; left; reflexivity|].
          cbn [fst snd]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
        * apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. right. right. right. exact Hiv.
      + eapply zf_hzin_keeps; [rewrite Esz1; exact Hsz| rewrite Ein1; exact Eq| exact Hdisj| | exact WMs].
        eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        rewrite <- Efile in Hx. split; [lia| exact I].
    - rewrite <- Efile. exact Hhead1.
    - rewrite <- Efile. exact Hzs1.
    - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj (proj1 F8) _)))))))).
      + intros _. change (s_src (g_strm g2)) with (s_src (g_strm g1)). rewrite Esrc1. reflexivity.
      + intros _. split.
        * intros _. change (s_src (g_strm g2)) with (s_src (g_strm g1)). rewrite Esrc1. left.
          split; [reflexivity|]. split; [exact Hoff1|].
          change (b_data (g_in g2)) with (lput data have bs). rewrite Elen0, Edata.
          unfold have, zw_have in Hcp. fold g1 in Hcp. lia.
        * intros E. exfalso. apply Hsz. change (g_size g2) with (g_size g1) in E. rewrite Esz1 in E. exact E.
    - exact Hin3.
    - intros _. exists (in_off g1). split; [change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
      split; [exact Hoff1|]. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy).
      change (b_data (g_in g2)) with (lput data have bs). rewrite Elen0, Edata.
      unfold have, zw_have in Hcp. fold g1 in Hcp. lia.
    - reflexivity.
    - reflexivity.
    - exact Elen.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  pose proof (art_live_store RT AF Σ2 m1 m3 file GZ_STATE_SIZE file (file + 184) KART1' Hin ltac:(lia)
                ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART3.
  assert (Eowng1 : owned (Some g1) = [(g_self g1, GZ_STATE_SIZE)] ++ (q, zlen data) :: zf_rest dblocks iblocks g1).
  { change (owned (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1).
    rewrite (zf_owned_split _ _ g1 q ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Eq)). reflexivity. }
  assert (Eog : owned (Some g2) = owned (Some g1)).
  { change (owned (Some g2)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
    rewrite (zf_owned_split _ _ g2 q ltac:(change (g_size g2) with (g_size g1); rewrite Esz1; exact Hsz)
               ltac:(change (b_ptr (g_in g2)) with (b_ptr (g_in g1)); rewrite Ein1; exact Eq)).
    rewrite Eowng1, Elen. reflexivity. }
  assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some g1))))
    by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
  destruct (Lown c st m1 m3 _ (wz (bv_unsigned sp + -160)) tp lo Kenv1) as [Henv3 Hf3].
  { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
    pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
  { exact WMs. }
  { assumption. }
  assert (HW3 : WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σ2 (d + copy) g2 st
                  m3 (wtc v0 v8 len file)).
  { split.
    { split; [exact Edir|].
      split; [change (x_pos (g_x g2)) with (x_pos (g_x g1) + copy); lia|].
      split.
      { unfold gz_used in Eu |- *. change (x_pos (g_x g2)) with (x_pos (g_x g1) + copy).
        change (g_seek g2) with (g_seek g1). change (g_skip g2) with (g_skip g1). lia. }
      split; [intros _; exists (in_off g1); change (s_src (g_strm g2)) with (s_src (g_strm g1)); exact Esrc1|].
      split.
      { intros _ _. change (in_off g2) with (in_off g1). change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy).
        change (g_size g2) with (g_size g1). rewrite Esz1. unfold have, zw_have in Hcp. fold g1 in Hcp. lia. }
      split.
      { intros Hfg _. change (in_off g2) with (in_off g1).
        destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Z0|Z0]; [exact (Hoff0 Z0)| exact (Hfl Hfg Z0)]. }
      split; [eapply zw_szk; [exact Hszw| change (g_mode g2) with (g_mode g1); reflexivity
                     | change (g_size g2) with (g_size g1); reflexivity
                     | change (x_pos (g_x g2)) with (x_pos (g_x g1) + copy); lia]|].
      apply (zw_siw_tr g g1 g2 Hsiw).
      - intros _. exists (in_off g1). change (s_src (g_strm g2)) with (s_src (g_strm g1)). exact Esrc1.
      - change (g_size g2) with (g_size g1). reflexivity.
      - change (g_want g2) with (g_want g1). reflexivity. }
    split; [rewrite Eog; split; [exact Henv3| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1
                                                                             | split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr' (Ltrans _ _ _ _ _ _ _ _ _
                     (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Kfr1 ltac:(rewrite Esp; lia) (fun x _ => I))
                     (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf3 ltac:(rewrite Esp; lia) (fun x _ => I))))|].
    split; [exact Htcs|]. split; [exact FRt1|]. split; [exact FRs1|].
    split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
    split; [exact Hrel3|].
    split; [change (gz_ok (set_pos (x_pos (g_x g1) + copy) (set_ain (s_ain (g_strm g1) + copy)
                                                              (set_inb (lput data have bs) g1))));
            apply zw_ok_cp; [exact Hok'| exact Elen0| lia| lia]|].
    split; [split; [intros E; exfalso; change (g_size g2) with (g_size g1) in E; rewrite Esz1 in E; exact (Hsz E)
                   | exact (proj2 Hfresh')]|].
    split; [exact Hmsg'|]. split; [exact Houtk'|].
    split; [exact (ubuf_buf c st st m1 m3 sp _ Bf len buf HspB ltac:(lia) ltac:(rewrite Esp; lia) Hf3 Kbf1)|].
    split; [exact HART3|]. split; [assumption|]. split; [exact Hstk1|].
    split; [rewrite Efr2; exact Efr|]. split; [rewrite Esp02; exact Esp0|].
    split; [destruct VC as (Ev & Hc0 & _); split; [congruence| split; [exact Hc0|]]; zw_err_far Herr1 MUs WMs|].
    (* the copy moves [copy] bytes of [buf] into the pending input *)
    split.
    { assert (HW : Phi g2 + (C + KC) * (zlen buf - d - copy) <= Phi g1 + (C + KC) * (zlen buf - d)).
      { apply (cr_move C KC phi HC HKC g1 g2 0 copy); [apply Z.le_refl| clear - Hcp; lia| | reflexivity| reflexivity| reflexivity| ].
        - change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy). lia.
        - intros E. unfold gz_ind. change (s_ain (g_strm g2)) with (s_ain (g_strm g1) + copy).
          rewrite E, Z.add_0_r. lia. }
      replace (zlen buf - (d + copy)) with (zlen buf - d - copy) by lia. lia. }
    split; [lia|].
    rewrite Eog. exact (live_keep_trans _ _ _ _ _ _ _ Hlkc Hlk2). }
  replace (len - d + - copy) with (len - (d + copy)) by lia.
  (* beqz s11: all of buf in *)
  zstep. brf K3.
  - (* B: ld a0,24(sp); j 0x98c98; the epilogue *)
    assert (E0 : len - d - copy = 0) by (first [exact K3| apply (mod64_int_eq_l _ 0 K3); lia| lia]).
    zstep. zstep.
    eapply (evt_mono bsegs); [eapply (zw_exit g g2 len file Bf (d + copy) len buf Σ0 Σ2); [exact Kenv0| exact Hmode
                                                                                 | exact HW3| exact Hfc| lia
                                                                                 | right; reflexivity| exact Hlo
                                                                                 | exact Hsp63| exact Hnz| exact Hhi]|].
    intros ms' Hms'. left. split; [exact E0| exact Hms'].
  - assert (N0 : len - d - copy <> 0) by (first [exact K3| intro E; apply K3; rewrite E; reflexivity| lia]).
    (* B: mv a0,s1; li a1,0; jal gz_comp (buf + d + copy already in s4) *)
    zstep. zstep. zstep.
    replace (Bf + d + copy) with (Bf + (d + copy)) by lia.
    apply evt_done. right. split; [exact N0|]. exists m3. do 15 eexists. split; [reflexivity|].
    split; [exact Hfc| exact HW3].
Qed.

Hypothesis Hcomp : gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

(** A gz_comp(state, Z_NO_FLUSH) call from the body with the buffers allocated and the pending input in [in]
    (return address [rpc]): it succeeds ([gz_comp_stmt2A]), back with nothing pending (CALLC of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v). *)
Lemma zw_callc : forall (g gh : G) (file Bf d : Z) (buf : list Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell)
    (c : Cl) (s st : St) (m mm : mem) (lo : Z) (tcs : list cell) (rpc : Z) {B : Type} (K : G * Z -> M St B)
    (Q : B -> St -> config -> Prop) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (t0 t1 t2 x0 x1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  WIA sp tp sv c s m lo file Bf buf g Σ0 Σc d gh st mm tcs -> d <= zlen buf ->
  frm0 fc -> 0 < s_ain (g_strm gh) < 2 ^ 31 -> g_size gh <> 0 -> wr_ok s (g_fd g) -> 0 < file ->
  file + GZ_STATE_SIZE < 2 ^ 63 ->
  lo <= bv_unsigned sp - stack_of FGz_write -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP -> ubufA cl_frames c sp Bf (zlen buf) ->
  (length (rt_frames RT Σ0) + fk_of FGz_write <= FRAMES_MAX)%nat -> CW g (zlen buf) <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_write) <= LIVE_MAX ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (entry_st (wz rpc) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 x1 (wz file) (wz 0) a2 a3 a4 a5 a6 a7 x2 x3
                  x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc 0x9a984 mm)) cf ->
  (forall (Σ3 : rts RT) (g3 : G) (st1 : St) (m1 : mem) (cf3 : config)
          (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F3 : bvmap 5 word) (fc3 : bv 32),
     WIA sp tp sv c s m lo file Bf buf g Σ0 Σ3 d g3 st1 m1 tcs -> frm0 fc3 -> s_ain (g_strm g3) = 0 ->
     g_size g3 = g_size gh ->
     ASTA RT Σ3 (fun _ => True)
       (eq (MS (mkR (wz rpc) (wz (bv_unsigned sp + -160)) gp tp u0 u1 u2 x0 x1 (gzw 0) b1 b2 b3 b4 b5 b6 b7 x2 x3 x4
                    x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6)
               F3 (ret_pc (wz rpc)) fc3 None m1 (seg_rom bsegs))) cf3 ->
     implMA bsegs node nstep obsF (K (g3, 0)) st1 Q cf3) ->
  implMA bsegs node nstep obsF (mbind (gz_comp gops gfuel gh Z_NO_FLUSH) K) st Q cf.
Proof using Hcomp HKC HC Hlvi Hfkc Hfkz Hfki Hnobs Hkeptf Hwr_frame Hlaws client Hstk_rt Hstk_c Hpcc pc_of AF.
  intros g gh file Bf d buf Σ0 Σc sp gp tp sv c s st m mm lo tcs rpc B K Q PMc mo0 cf t0 t1 t2 x0 x1 a2 a3 a4 a5 a6
         a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc HZ Hdl Hfc Hain Hsz Hwr Hnz Hhi Hlo Hsp Hsp0 Htop HBsp Hfk
         Hcr Hlvr Hfd HM HA Hk.
  destruct HZ as (Hwk & Henv' & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                  & Hbf' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  unfold RT_STACK in Hstk_rt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -160)) = bv_unsigned sp + -160)
    by (apply unsigned_lit; unfold USTACK_TOP in Htop; lia).
  pose proof (Hcomp gh file Z_NO_FLUSH 0) as HCo. rewrite Hpcc in HCo.
  (* the pending input's gz_comp is prepaid *)
  assert (Hcrc0 : rt_credit RT Σ0 - CW g (zlen buf) + (cr_comp C KC phi gh + (C + KC) * (zlen buf - d))
                  <= rt_credit RT Σc)
    by (rewrite (cr_comp_pend C KC phi) by lia; exact Hcrc).
  assert (Hsk0 : 0 <= g_skip gh) by (pose proof Hok' as Hkq; unfold gz_ok in Hkq; intuition lia).
  pose proof (cr_compN_le C KC phi HC HKC gh Hsk0) as HcN.
  assert (HcrN : rt_credit RT Σ0 - CW g (zlen buf) + (cr_compN C KC phi gh + (C + KC) * (zlen buf - d))
                  <= rt_credit RT Σc) by lia.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - apply HCo; [unfold Z_BLOCK, Z_NO_FLUSH; lia | exact Emode' | exact Hfresh' | exact Hmsg' | exact Houtk' | lia
               | exact Hsz].
  - exact Henv'.
  - split.
    { split; [split; [split; [exact Efile| exact Hrel']|]| reflexivity].
      intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| exact Hhi]]. }
    split; [rewrite gzw_wz; reflexivity|].
    split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr' Hwr)|].
    split.
    + intros bs off ua Esrc Ha. destruct (Hsr Ha) as [o Eo]. rewrite Eo in Esrc. discriminate Esrc.
    + split; [intros bs off Esrc Ha; destruct (Hsr Ha) as [o Eo]; rewrite Eo in Esrc; discriminate Esrc
             | exact (proj2 (proj2 VC))].
  - cbv beta. destruct (s_src (g_strm gh)) as [off|bs off] eqn:Es; [constructor|].
    constructor; [| constructor]. intros Hn. exfalso.
    destruct (Hsr ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate.
  - rewrite Esp. lia.
  - rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 HM).
  - exact HART.
  - split; [rewrite Esp; exact Hstk|]. split; [rewrite Esp0; exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
    rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - destruct VC as [Ev Hc0]. rewrite Esp, (rt_ceil_vsh RT Σ0 Σc Ev). lia.
  - rewrite Efr. lia.
  - eapply cr_fit; [| | exact HcrN]; [apply Z.mul_nonneg_nonneg; lia| lia].
  - lia.
  - exact HA.
  - intros [g3 r] st1 cf3 (Σ3 & HA2 & Hfr3' & Hcr3' & Hsp03' & Hvsh3' & Hlv3' & Hlk3').
    cbv beta in Hcr3'. unfold cr_back in Hcr3'. cbn [fst] in Hcr3'.
    destruct (asta_eq RT Σ3 _ _ cf3 HA2) as (ms3 & (Hpost & Haft) & HA3).
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & m1 &
                       -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
    destruct Haft as (HART3 & Hmi3 & Hstk3). rewrite Esp in Hstk3. cbn [ms_mem fst snd] in *.
    destruct HR3 as (((Ea0 & Hgzf3) & Hfresh3 & Hmsg3 & Hout3) & Hwb & Eu3 & Hr & Esz & Ep3 & Hain3 & Edir3 & Hnf3
                     & Hain0 & Herr3).
    specialize (Hnf3 Hsz). subst r b0.
    pose proof Hgzf3 as [[Hfile3 Hrel3] Hok3]. destruct (Hok3 g3 eq_refl) as [Hgok3 _].
    destruct Hwb as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hsw3).
    apply (Hk Σ3 g3 st1 m1 cf3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc3); [| exact Hfc3 | exact Hain0
                                                                                | exact (Esz Hsz) | exact HA3].
    split.
    { split; [rewrite Edir3; exact Edir|]. split; [rewrite Ep3; exact Ep|]. split; [rewrite Eu3; exact Eu|].
      destruct (Hsr3 Hsr Hrr) as [Hsra Hrra]. split; [exact Hsra|]. split; [exact Hrra|].
      split; [intros _ E; exfalso; exact (E Hain0)|].
      split; [eapply zw_szk; [exact Hszw| exact Emd3| exact (Esz Hsz)| clear - Ep3; lia]|].
      exact (conj (fun H => Hsi3 (proj1 Hsiw H)) (fun H => Hsw3 (proj2 Hsiw H))). }
    split; [exact Henv3|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr3 ltac:(rewrite Esp; lia) (fun x H => H)))|].
    split; [exact Htcs|].
    split; [apply (rw_cells_agree bsegs mm m1 _ _ FRt); intros x Hx; eapply Labove; [exact Hfr3| rewrite Esp; lia| pose proof (zw_errno_lo Σc mm (bv_unsigned x) HART ltac:(rewrite Esp in *; lia)); unfold ERRNO_IV; cbn [outside]; split; [lia| exact I]]|].
    split; [apply (rw_cells_agree bsegs mm m1 _ _ FRs); intros x Hx; eapply Labove; [exact Hfr3| rewrite Esp; lia| pose proof (zw_errno_lo Σc mm (bv_unsigned x) HART ltac:(rewrite Esp in *; lia)); unfold ERRNO_IV; cbn [outside]; split; [lia| exact I]]|].
    split; [exact Hfile3|]. split; [rewrite Efd3; exact Efd|]. split; [rewrite Emd3; exact Emode'|].
    split; [exact Hrel3|]. split; [exact Hgok3|]. split; [exact Hfresh3|]. split; [exact Hmsg3|]. split; [exact Hout3|].
    split; [exact (ubuf_bufE Σc mm c st st1 mm m1 sp _ Bf (zlen buf) buf HBsp HART ltac:(destruct Henv' as (_ & _ & _ & _ & Hcf & _); exact Hcf) ltac:(rewrite Esp0; lia) ltac:(lia) ltac:(rewrite Esp; lia) Hfr3 Hbf')|].
    split; [exact HART3|]. split; [exact Hmi3|]. split; [exact Hstk3|].
    split; [congruence|]. split; [congruence|].
    split; [destruct VC as (Ev & Hc0 & _); split; [congruence| split; [exact Hc0| exact Herr3]]|].
    split; [assert (Es3 : gz_skp g3 = gz_skp gh) by (unfold gz_skp; unfold gz_used in Eu3; lia);
            pose proof (gz_Phi_split C KC phi g3) as P3; pose proof (gz_Phi_split C KC phi gh) as Ph;
            unfold cr_compN, cr_backN in *; unfold cr_comp in Hcrc0; rewrite Es3 in P3; lia|].
    split; [lia| exact (live_keep_trans _ _ _ _ _ _ _ Hlkc Hlk3')].
Qed.

(** [wr_ok_dir] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v. *)
Lemma zw_ok_dir : forall (g : G) v a p, gz_ok g -> 0 <= a < 2 ^ 32 -> - POS_MAX <= p <= POS_MAX ->
  gz_ok (set_pos p (set_ain a (set_src v g))).
Proof using. intros g v a p H Ha Hp. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. intuition lia. Qed.

(** A store into the state block or gz_write's own frame keeps the runtime's invariant. *)
Lemma zw_ok_pos : forall (g : G) p, gz_ok g -> - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p g).
Proof using. intros g p H Hp. unfold gz_ok in *. destruct g; cbn in *. intuition lia. Qed.

Lemma zw_art_fs : forall (Σ : rts RT) (m m' : mem) (file lo sp : Z), ART RT Σ m ->
  In (file, GZ_STATE_SIZE) (rt_live RT Σ) -> rt_sp0 RT Σ - STACK_WIN <= lo -> lo <= sp - 160 -> sp <= USTACK_TOP ->
  munch [(file, file + 184); (sp + -160, sp)] m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof using AF lv_of fk_of Hlvi Hfkz Hfki Hfkc.
  intros Σ m m' file lo sp H Hin H1 H2 H3 MU WM.
  apply (af_frame RT AF Σ m m' lo H); [lia| |exact WM].
  intros x Hx. apply MU. cbn [outside]. split.
  - intros Hab. apply Hx. right; right; left. exists file, GZ_STATE_SIZE. split; [exact Hin| unfold GZ_STATE_SIZE; lia].
  - split; [| exact I]. intros Hab. apply Hx. left. lia.
Qed.

Ltac zw_shrd KART Hin MUs WMs Σc mm file lo sp a RD :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    let HA_ := fresh "HA_" in let Hacc_ := fresh "Hacc_" in let SH_ := fresh "SH_" in
    pose proof (zw_art_fs Σc mm mc file lo (bv_unsigned sp) ltac:(unfold keep in KART; exact KART) Hin
                  ltac:(lia) ltac:(lia) ltac:(lia) MUs WMs) as HA_;
    pose proof (af_acc_live RT AF Σc mc _ _ HA_ Hin) as (_ & Hacc_); unfold GZ_STATE_SIZE in Hacc_;
    pose proof (acc_zero_byte mc _ _ a Hacc_ ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH_;
    clear Hacc_ HA_;
    pose proof (bytes_at_ov_read bsegs mc _ _ 0 1 SH_ ltac:(cbn; lia)) as RD;
    rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH_
  end.

(** 1.4's direct round up to gz_comp's entry, from 0x8941c (nothing pending): 48(sp) := &next_in, next_in := buf,
    40(sp) := the avail_in check's bound, s10 := min(len, UINT_MAX) = len, avail_in := len; then gz_comp. *)
Lemma zw_dpre : forall (g gx : G) (len file Bf : Z) (buf : list Z) (Σ0 Σc : rts RT) (sp gp tp : word)
    (sv : list cell) (c : Cl) (s st : St) (m mm : mem) (lo : Z) (j0 j8 j16 j24 j32 j40 : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 : word) (t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> cells_size sv = 104%nat ->
  WIA sp tp sv c s m lo file Bf buf g Σ0 Σc 0 gx st mm (ztcw j0 j8 j16 j24 j32 j40 file) ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> lo + 160 <= bv_unsigned sp ->
  bv_unsigned sp < 2 ^ 63 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> bv_unsigned sp + 16 <= USTACK_TOP ->
  ubufA cl_frames c sp Bf len -> zlen buf = len -> 0 < len < 2 ^ 31 -> 0 < Bf -> Bf + len < 2 ^ 63 -> g_size gx <> 0 -> s_ain (g_strm gx) = 0 ->
  evt bsegs
    (fun ms => exists (m3 : mem) (v40 : word),
       ms = entry_st (wz 0x98b28) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2
              (wz ((file + 144) ≫ 3 + 2147450880)) (wz file) (wz file) (wz 0) a2 a3 a4 a5 a6 a7
              (wz ((file + 136) ≫ 3 + 2147450880)) (wz (file + 144)) (wz (file + 16)) (wz len) (wz 2147450880)
              (wz (-1)) (wz 4294967295) (wz ((file + 16) ≫ 3 + 2147450880)) (wz len) (wz len) t3 t4 t5 t6 F fc 0x9a984 m3
       /\ env_A addr env cl_live cl_frames RT Σc c st m3 (owned (Some gx)) (wz (bv_unsigned sp + -160)) tp lo
       /\ frame c s st m m3 sp ERRNO_IV
       /\ rw_cells bsegs m3 (bv_unsigned sp + -160) [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 v40; C8 (wz (file + 136))]
       /\ rw_cells bsegs m3 (bv_unsigned sp + -104) sv
       /\ gz_relA m3 file (set_ain len (set_src (SrcUser buf 0) gx)) /\ bytes_at bsegs m3 (file + 136) (le8 (wz Bf))
       /\ bytes_at bsegs m3 Bf (gz_bytes buf)
       /\ ART RT Σc m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo (bv_unsigned sp + -160) /\ errno_cellA m3)
    (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 144) ≫ 3 + 2147450880)) (wz file) a0 a1
             a2 a3 a4 a5 a6 a7 (wz (file + 40)) (wz (file + 144)) (wz 2147450880) (wz Bf) x6 x7 (wz (file + 136)) x9
             x5 (wz len) t3 t4 t5 t6)
        F (wz 0x98ac0) fc None mm (seg_rom bsegs)).
Proof using Hlvi Hfkc Hfkz Hfki fk_of AF Hkeptf Hzri Hzrd Hlaws client.
  intros g gx len file Bf buf Σ0 Σc sp gp tp sv c s st m mm lo j0 j8 j16 j24 j32 j40 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5
         a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 F fc Henv0 Hsv HZ Hnz Hhi Hsep Hlo Hsp63 Hsp0 Htop HspB Ebl Hlen HB0 HB1 Hsz Ha0.
  destruct HZ as (Hwk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                  & Hok' & Hfresh' & Hmsg' & Houtk' & Hbf' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  pose proof Hfields as Hfields0.
  destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct (F1 Hsz) as (pin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in gx)) = 2 * g_size gx) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)) by (rewrite Efile; inversion Hlive; assumption).
  assert (HstkF : stk bsegs mm (bv_unsigned sp + -160) (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells bsegs _ _ _ FRt) as S1. rewrite Htcs in S1.
    change (Z.of_nat 56) with 56 in S1. replace (bv_unsigned sp + -160 + 56) with (bv_unsigned sp + -104) in S1 by lia.
    pose proof (stk_of_rw_cells bsegs _ _ _ FRs) as S2. rewrite Hsv in S2. change (Z.of_nat 104) with 104 in S2.
    replace (bv_unsigned sp + -104 + 104) with (bv_unsigned sp) in S2 by lia.
    exact (stk_merge bsegs mm _ _ _ S1 S2 ltac:(lia)). }
  pose proof (Lpop c st mm (owned (Some gx)) sp (wz (bv_unsigned sp + -160)) tp lo s m (owned (Some g)) Henv' Henv0
                ltac:(rewrite Esp; lia) ltac:(rewrite Esp; exact HstkF)) as HenvS.
  clear HstkF.
  pose proof (keep_intro _ Henv') as Kenv'. clear Henv'.
  pose proof (keep_intro _ HenvS) as KenvS. clear HenvS.
  pose proof (keep_intro _ Hfr') as Kfr. clear Hfr'.
  pose proof (keep_intro _ Hfields0) as Kfields. clear Hfields0.
  pose proof (keep_intro _ Hmem) as Kmem.
  pose proof (keep_intro _ Hz) as Kz. clear Hz.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Hbf') as Kbf. clear Hbf'.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof Hmem as Hm. destruct Hm as (Hinb & _). specialize (Hinb Hsz). clear Hmem.
  pose proof (keep_intro _ Hinb) as KHin. clear Hinb.
  pose proof (munch_refl [(file, file + 184); (bv_unsigned sp + -160, bv_unsigned sp)] mm) as MUs.
  pose proof (wmono_refl bsegs mm) as WMs.
  assert (Hsep' : file + 248 <= bv_unsigned sp + -160) by (unfold GZ_STATE_SIZE in Hsep; lia).
  unfold ztcw in FRt.
  (* sd s8,48(sp) *)
  zstep.
  zw_shrd KART Hin MUs WMs Σc mm file lo sp (file + 136) RD136.
  (* B: srl s2,s8,3; add s2,s2,s4; lbu a0,0(s2); bnez a0 *)
  zstep. try rewrite (Z.mod_small (file + 136) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep. zstep. first [if_lit | br K1].
  (* B: mv a1,s4 (the shadow base, s4 is reused); sd s5,136(s1): next_in = buf (A: sd s4,136(s1)) *)
  zstep. zstep.
  (* add s4,s1,16; li s7,-1; and s6,s3,7; srl s8,s7,32; add s6,s6,3; sd s6,40(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  (* B: srl s9,s4,3; mv s6,a1; add s9,s9,a1; mv s5,s11; mv s10,s5; bltu s5,s8 *)
  zstep. try rewrite (Z.mod_small (file + 16) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. try rewrite (Z.mod_small (file + 16) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep. zstep. zstep.
  idtac "DP-D". br K2. idtac "DPRE-BLTU".
  (* lb a0,0(s0); bnez a0: avail_in's check *)
  zw_shrd KART Hin MUs WMs Σc mm file lo sp (file + 144) RD144.
  zstep. zstep. first [if_lit | br K3].
  (* sw s10,144(s1): avail_in = len *)
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
  (* mv a0,s1; li a1,0; jal gz_comp *)
  zstep. zstep. zstep.
  idtac "DPRE-WALKED".
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m3 end.
  unfold keep in KART, KHin, Kenv', KenvS, Kfr, Kz, Krel, Kbf, Kfields, Kmem, Kenv0.
  pose proof (zw_art_fs Σc mm m3 file lo (bv_unsigned sp) KART Hin ltac:(lia) ltac:(lia) ltac:(lia) MUs WMs) as HART3.
  assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some gx))))
    by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
  destruct (Lown c st mm m3 (owned (Some gx)) sp tp lo KenvS) as [HenvS3 Hf3].
  { eapply munch_weaken; [| exact MUs]. intros x [Hx1 Hx2]. cbn [outside].
    pose proof (outside_mem _ _ _ x Hin_b Hx2). split; [lia| split; [clear - Hx1 Hlo; lia| exact I]]. }
  { exact WMs. }
  { assumption. }
  pose proof (Lpush c st m3 m3 (owned (Some gx)) sp (wz (bv_unsigned sp + -160)) tp lo HenvS3 ltac:(rewrite Esp; lia)
                ltac:(apply munch_refl) (wmono_refl bsegs m3) ltac:(assumption)) as Henv3.
  pose proof (ubuf_buf c st st mm m3 sp sp Bf len buf HspB ltac:(lia) (Z.le_refl _) Hf3 Kbf) as Hbf3.
  assert (Hni3 : bytes_at bsegs m3 (file + 136) (le8 (wz Bf))).
  { pose proof (rw_cells_bytes_at bsegs _ _ _ Hzs) as Hb. cbn [cells_bytes cbytes] in Hb.
    apply bytes_at_app in Hb. exact (proj1 Hb). }
  assert (Hbelow : Forall (fun iv => Bf + zlen buf <= fst iv \/ snd iv <= Bf) (fp_of addr (owned (Some gx)))).
  { apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hpk). cbn [fst snd].
    rewrite Forall_forall in Hlive. pose proof (Hlive (p, k) Hpk) as Lp. cbn [fst snd] in Lp.
    pose proof HspB as [HspB' | (Hn8 & f & fk & Hinf & Hf1 & Hf2)].
    - right. pose proof (af_live_range RT AF Σc mm _ _ KART Lp) as (_ & Lb & _). lia.
    - destruct (fbuf_loc Σc mm c f fk KART Hcf Hinf) as (_ & _ & Ap).
      destruct (Ap _ _ Lp) as [A1|A1]; [left| right]; lia. }
  assert (Hin3 : u8arr bsegs m3 inp (gz_bytes (b_data (g_in gx)))).
  { assert (Linp : addr pin + zlen (b_data (g_in gx)) <= bv_unsigned sp + -160).
    { pose proof Hlive as R. cbn [GzContracts.owned] in R. unfold gz_allocs in R.
      rewrite (zf_owned_split _ _ gx pin Hsz Epin) in R.
      apply Forall_inv_tail in R. apply Forall_inv in R. cbn [fst snd] in R.
      pose proof (af_live_range RT AF Σc mm _ _ KART R) as (_ & Lb & _). lia. }
    assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gx <= file).
    { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gx pin Hsz Epin) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
    eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
    unfold zlen in Hdl, Linp. rewrite ?Einp, <- ?Einp in Linp |- *. repeat split; try exact I; try lia; try (left; lia); try (right; lia). }
  assert (Hrel3 : gz_relA m3 file (set_ain len (set_src (SrcUser buf 0) gx))).
  { set (g2 := set_ain len (set_src (SrcUser buf 0) gx)). rewrite Efile.
    eapply (gz_rel_zin2 bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m3 gx g2 nxt inp outp start skip ni Bf no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    1: exact Hsz.
    1: exact Kfields.
    1: exact Kmem.
    1: rewrite <- Efile; exact Kz.
    1: exact Hdisj.
    1: exact Hrng.
    1: { eapply disj_all_keeps; [exact MUs| exact WMs|].
         unfold disj_all, zf_rest_ivs. apply Forall_cons.
         - cbn [fst snd disjoint_from]. rewrite <- Efile. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *.
           repeat split; try exact I; lia.
         - apply Forall_forall. intros iv Hiv.
           assert (S : disjoint_from [(addr (g_self gx), addr (g_self gx) + GZ_OFF_STRM + ZSTREAM_PUB);
                                      (addr pin, addr pin + zlen (b_data (g_in gx)))] (fst iv) (snd iv - fst iv))
             by (eapply zf_rest_sep; [exact Hsz| exact Epin| exact Hdisj| exact Hiv]).
           assert (Hivlo : snd iv <= bv_unsigned sp + -160).
           { try unfold fp_of in Hiv. apply in_map_iff in Hiv as ([q k] & <- & Hqk). cbn [fst snd].
             pose proof Hlive as R. cbn [GzContracts.owned] in R. unfold gz_allocs in R.
             rewrite (zf_owned_split _ _ gx pin Hsz Epin) in R.
             apply Forall_inv_tail in R. apply Forall_inv_tail in R. rewrite Forall_forall in R.
             pose proof (R (q, k) Hqk) as Lq. cbn [fst snd] in Lq.
             pose proof (af_live_range RT AF Σc mm _ _ KART Lq) as (_ & Lb & _). lia. }
           cbn [disjoint_from] in S |- *. rewrite <- Efile in S. unfold GZ_OFF_STRM, ZSTREAM_PUB in S.
           destruct S as (S1 & S2 & _). repeat split; try exact I; lia. }
    1: rewrite <- Efile; exact Hhead.
    1: rewrite <- Efile; exact Hzs.
    1: { refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj _ _)))))))).
         - intros _; exact I.
         - first [exact (proj1 F8) | (intros Hc; apply (proj1 F8); revert Hc; unfold comp_live; cbn; tauto)].
         - intros _. split; [intros _; cbn; exact I | intros Hz0; exfalso; exact (Hsz Hz0)]. }
    1: exact Hin3.
    1: { intros _. exists Bf.
         repeat (first [exact Hbf3
                       | (change (gz_fp addr dblocks iblocks g2) with (fp_of addr (owned (Some gx))); exact Hbelow)
                       | match goal with |- _ /\ _ => split end | (rewrite Ebl; lia) | (change (s_ain (g_strm g2)) with len; lia) | lia
                       ]).
         all: rewrite ?Ebl; lia. }
    all: reflexivity. }
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [split; [exact Henv3| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hf3 ltac:(lia) (fun x _ => I)))|].
  split; [exact FRt|]. split; [exact FRs|].
  split; [exact Hrel3|].
  split; [exact Hni3|]. split; [exact Hbf3|].
  split; [exact HART3|]. split; [assumption|]. split; [exact Hstk|].
  destruct VC as (_ & _ & Her).
  refine (errno_munch mm m3 _ Her MUs WMs _); cbn [disjoint_from].
  pose proof (zw_errno_far Σc mm file GZ_STATE_SIZE KART Hin). pose proof (zw_errno_lo Σc mm lo KART ltac:(rewrite Esp0; lia)).
  unfold GZ_STATE_SIZE in *. repeat split; try exact I; lia.
Qed.

Ltac zw_shrd1 KART Hin MUs WMs Σc mm file a RD :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    let HA_ := fresh "HA_" in let Hacc_ := fresh "Hacc_" in let SH_ := fresh "SH_" in
    pose proof (art_live_store RT AF Σc mm mc file GZ_STATE_SIZE file (file + 184)
                  ltac:(unfold keep in KART; exact KART) Hin ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HA_;
    pose proof (af_acc_live RT AF Σc mc _ _ HA_ Hin) as (_ & Hacc_); unfold GZ_STATE_SIZE in Hacc_;
    pose proof (acc_zero_byte mc _ _ a Hacc_ ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH_;
    clear Hacc_ HA_;
    pose proof (bytes_at_ov_read bsegs mc _ _ 0 1 SH_ ltac:(cbn; lia)) as RD;
    rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH_
  end.

(** The direct round (1.4: GzWrite.gz_wdir_loop's first round), from 0x8941c with nothing pending: zw_dpre to the
    gz_comp call at 0x8947c, the call, then x.pos + len, next_in back at [in], and [len]. *)
Lemma zw_dround : forall (g : G) (len file Bf : Z) (buf : list Z) (Σ0 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (j0 j8 j16 j24 j32 j40 : list byte),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) -> ART RT Σ0 m ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 < len < 2 ^ 31 -> zlen buf = len ->
  gz_used g + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_write -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP -> ubufA cl_frames c sp Bf len -> 8 <= len -> 0 < Bf -> Bf + len < 2 ^ 63 ->
  acc bsegs m Bf len /\ rng_class RT Σ0 Bf len ->
  (length (rt_frames RT Σ0) + fk_of FGz_write <= FRAMES_MAX)%nat -> CW g (zlen buf) <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_write) <= LIVE_MAX ->
  forall n (Σc : rts RT) (gx : G) (st : St) (mm : mem) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
         (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc 0 gx st mm
    (ztcw j0 j8 j16 j24 j32 j40 file) ->
  frm0 fc -> g_size gx <> 0 -> s_ain (g_strm gx) = 0 -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 144) ≫ 3 + 2147450880)) (wz file) a0 a1
             a2 a3 a4 a5 a6 a7 (wz (file + 40)) (wz (file + 144)) (wz 2147450880) (wz Bf) x6 x7 (wz (file + 136)) x9
             x5 (wz len) t3 t4 t5 t6)
        F (wz 0x98ac0) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_wdir_loop gops gfuel n (set_src (SrcUser buf 0) gx) len)
       (fun y => match y with
                 | (g3, None) => gret gops (set_src (SrcIn 0) g3, len)
                 | (g3, Some lft) => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0)
                 end)) st
    (zw_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hcomp HKC HC Hlvi Hfkc Hfkz Hfki Hnobs AF Hkeptf Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_c Hpcc pc_of gunr_munr gbind_mbind gret_mret.
  intros g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32 j40 Henv0
         Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB H8 HB0 HB1 HBrng Hfk Hcr Hlvr n Σc gx st mm
         PMc mo0 cf ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 F fc HZ Hfc Hsz Ha0 Hfd HM HA.
  destruct n as [|n].
  { cbn [gz_wdir_loop]. rewrite gunr_munr, gbind_mbind. apply (implMA_bindK nstep Hnobs). apply implMA_unr. }
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  unfold RT_STACK in Hstk_rt. assert (Hlo160 : lo + 160 <= bv_unsigned sp) by lia.
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  pose proof HZ as (Hwk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & Hbf' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  cbn [gz_wdir_loop]. replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite !gbind_mbind.
  lazymatch goal with |- context [gz_comp gops gfuel ?G2 Z_NO_FLUSH] => set (g2 := G2) end.
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
            (fun ms => exists (m3 : mem) (v40 : word),
       ms = entry_st (wz 0x98b28) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2
              (wz ((file + 144) ≫ 3 + 2147450880)) (wz file) (wz file) (wz 0) a2 a3 a4 a5 a6 a7
              (wz ((file + 136) ≫ 3 + 2147450880)) (wz (file + 144)) (wz (file + 16)) (wz len) (wz 2147450880)
              (wz (-1)) (wz 4294967295) (wz ((file + 16) ≫ 3 + 2147450880)) (wz len) (wz len) t3 t4 t5 t6 F fc 0x9a984 m3
       /\ env_A addr env cl_live cl_frames RT Σc c st m3 (owned (Some gx)) (wz (bv_unsigned sp + -160)) tp lo
       /\ frame c s st m m3 sp ERRNO_IV
       /\ rw_cells bsegs m3 (bv_unsigned sp + -160) [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 v40; C8 (wz (file + 136))]
       /\ rw_cells bsegs m3 (bv_unsigned sp + -104) (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
       /\ gz_relA m3 file g2 /\ bytes_at bsegs m3 (file + 136) (le8 (wz Bf))
       /\ bytes_at bsegs m3 Bf (gz_bytes buf)
       /\ ART RT Σc m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo (bv_unsigned sp + -160) /\ errno_cellA m3) cf HM HA).
  { intros ms <-.
    exact (zw_dpre g gx len file Bf buf Σ0 Σc sp gp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s st m mm lo
             j0 j8 j16 j24 j32 j40 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 F fc Henv0
             ltac:(reflexivity) HZ Hnz Hhi Hsep Hlo160 Hsp63 Hsp0 Htop HspB Ebl Hlen HB0 HB1 Hsz Ha0). }
  intros ms' c' (m3 & v40 & -> & HenvA3 & Hfr3 & FRt3 & FRs3 & Hrel3 & Hni3 & Hbf3 & HART3 & Hmi3 & Hstk3 & Herr3) HA3.
  (* gz_comp(state, Z_NO_FLUSH) on the caller's buffer *)
  apply (implMA_bindK nstep Hnobs).
  pose proof (Hcomp g2 file Z_NO_FLUSH Bf) as HCo. rewrite Hpcc in HCo.
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  assert (HW : Phi g2 + (C + KC) * (zlen buf - len) <= Phi gx + (C + KC) * zlen buf).
  { apply (cr_move C KC phi HC HKC gx g2 0 len); try lia; try reflexivity.
    change (s_ain (g_strm g2)) with len. lia. }
  assert (Hcrc0 : rt_credit RT Σ0 - CW g (zlen buf) + (cr_comp C KC phi g2 + (C + KC) * (zlen buf - len))
                  <= rt_credit RT Σc).
  { rewrite (cr_comp_pend C KC phi) by (change (s_ain (g_strm g2)) with len; lia).
    eapply cr_less; [| exact Hcrc]. rewrite Z.sub_0_r. exact HW. }
  assert (Hsk0 : 0 <= g_skip g2) by (pose proof Hok' as Hkq; unfold gz_ok in Hkq; change (g_skip g2) with (g_skip gx); intuition lia).
  pose proof (cr_compN_le C KC phi HC HKC g2 Hsk0) as HcN.
  assert (HcrN : rt_credit RT Σ0 - CW g (zlen buf) + (cr_compN C KC phi g2 + (C + KC) * (zlen buf - len))
                  <= rt_credit RT Σc) by lia.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - apply HCo; [unfold Z_BLOCK, Z_NO_FLUSH; lia| exact Emode'| | exact Hmsg'| exact Houtk'| | exact Hsz].
    + split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')].
    + change (s_ain (g_strm g2)) with len. lia.
  - exact HenvA3.
  - split.
    { split; [split; [split; [exact Efile| exact Hrel3]|]| reflexivity].
      intros g0 Eg0. inversion Eg0; subst g0. split; [| split; [lia| exact Hhi]].
      pose proof Hok' as Hq. unfold g2. unfold gz_ok in Hq |- *. destruct gx; cbn in *. unfold in_int in *. clear - Hq Hlen; intuition lia. }
    split; [rewrite gzw_wz; reflexivity|].
    split; [change (g_fd g2) with (g_fd gx); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr3 Hwr)|].
    split.
    + intros bs off ua Esrc Ha Hua Hub Hb.
      change (s_src (g_strm g2)) with (SrcUser buf 0) in Esrc. inversion Esrc; subst bs off.
      assert (Eua : wz (ua + 0) = wz Bf) by exact (le8_bytes_uniqueA m3 (file + GZ_OFF_STRM) _ _ Hb Hni3).
      apply (f_equal bv_unsigned) in Eua. rewrite !unsigned_lit in Eua by lia.
      change (s_ain (g_strm g2)) with len.
      destruct HspB as [HspB' | (Hn8 & f & fk & Hinf & Hf1 & Hf2)];
        [rewrite Esp; lia| exfalso; clear - Hn8 H8; lia].
    + split; [| exact Herr3].
      intros bs off Esrc Ha.
      change (s_src (g_strm g2)) with (SrcUser buf 0) in Esrc. inversion Esrc; subst bs off.
      rewrite Z.add_0_r. exact Hni3.
  - cbv beta. change (s_src (g_strm g2)) with (SrcUser buf 0). cbv iota.
    constructor; [| constructor]. cbv beta iota. intros Hn. rewrite Z.add_0_r. change (s_ain (g_strm g2)) with len.
    destruct HspB as [HspB' | (Hn8 & f & fk & Hinf & Hf1 & Hf2)]; [| exfalso; clear - Hn8 H8; lia].
    exact (bs_stack_mid Σ0 Σc m m3 (bv_unsigned sp) Bf len Bf len HART0 HART3 Esp0 (proj1 VC) ltac:(lia) HspB'
             ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (proj1 HBrng) (proj2 HBrng)).
  - rewrite Esp. lia.
  - rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 HM).
  - exact HART3.
  - split; [rewrite Esp; exact Hstk3|]. split; [rewrite Esp0; exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
    rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - destruct VC as (Ev & Hc0 & _). rewrite Esp, (rt_ceil_vsh RT Σ0 Σc Ev). lia.
  - rewrite Efr. lia.
  - eapply cr_fit; [| | exact HcrN]; [apply Z.mul_nonneg_nonneg; lia| lia].
  - lia.
  - exact HA3.
  - intros [g4 r] st1 cf4 (Σ4 & HA4 & Hfr4' & Hcr4' & Hsp04' & Hvsh4' & Hlv4' & Hlk4').
    cbv beta in Hcr4'. unfold cr_back in Hcr4'. cbn [fst] in Hcr4'.
    destruct (asta_eq RT Σ4 _ _ cf4 HA4) as (ms4 & (Hpost & Haft) & HA4e).
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF4 & fc4 & m4 &
                       -> & Hfc4 & Henv4 & Hfr4 & Hkp4 & HR4).
    destruct Haft as (HART4 & Hmi4 & Hstk4). rewrite Esp in Hstk4. cbn [ms_mem fst snd] in *.
    destruct HR4 as (((Ea0 & Hgzf4) & Hfresh4 & Hmsg4 & Hout4) & Hwb4 & Eu4 & Hr4 & Esz4 & Ep4 & Hain4 & Edir4 & Hnf4
                     & Hain0 & Herr4).
    specialize (Hnf4 Hsz). subst r b0.
    pose proof Hgzf4 as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 g4 eq_refl) as [Hgok4 _].
    destruct Hwb4 as (Emd4 & Efd4 & Hsr4 & Hsi4 & Hsw4).
    cbv beta iota. change (0 =? -1) with false. rewrite Hain0, Z.sub_0_r, Z.sub_diag. change (0 =? 0) with true.
    cbv iota.
    rewrite gret_mret. apply (implMA_retF nstep). cbv beta iota. rewrite gret_mret.
    set (gf := set_src (SrcIn 0) (set_pos (x_pos (g_x g4) + len) g4)).
    assert (Esk4 : gz_skp g4 = gz_skp g2).
    { unfold gz_skp. unfold gz_used in Eu4. rewrite Ep4 in Eu4. lia. }
    assert (Hcrf : rt_credit RT Σ0 - CW g (zlen buf) + (Phi gf + (C + KC) * (zlen buf - len)) <= rt_credit RT Σ4).
    { pose proof (gz_Phi_split C KC phi g4) as P4. pose proof (gz_Phi_split C KC phi g2) as P2.
      assert (EPf : Phi gf = Phi g4) by reflexivity.
      rewrite EPf.
      unfold cr_compN, cr_backN in *. unfold cr_comp in Hcrc0. rewrite Esk4 in P4. lia. }
    eapply (zw_retS g gf len file len Σ0 Σ4); [congruence| congruence| destruct VC as (Ev & _); congruence
                                               | rewrite Ebl, Z.sub_diag, Z.mul_0_r, Z.add_0_r in Hcrf; exact Hcrf
                                               | lia| exact (live_keep_trans _ _ _ _ _ _ _ Hlkc Hlk4')
                                               | exact mat_stable_true| exact (asta_pin RT Σ4 _ _ cf4 HA4e)|].
    intros ms <-.
    replace (ret_pc (wz 0x98b28)) with (wz 0x98b28) by (apply bv_eq; vm_compute; reflexivity).
    rewrite gzw_wz.
    pose proof Hrel4 as Hrel4'.
    destruct Hrel4' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
    rewrite Hain0 in Hzs.
    assert (Hsz4 : g_size g4 <> 0) by (rewrite (Esz4 Hsz); exact Hsz).
    assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ4)).
    { destruct Henv4 as (_ & _ & Hlive4 & _). rewrite Hfile4. inversion Hlive4; assumption. }
    assert (FRt4 : rw_cells bsegs m4 (bv_unsigned sp + -160)
                     [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 v40; C8 (wz (file + 136))]).
    { apply (rw_cells_agree bsegs m3 m4 _ _ FRt3); intros x Hx; eapply Labove; [exact Hfr4| rewrite Esp; lia
      | pose proof (zw_errno_lo Σc m3 (bv_unsigned x) HART3 ltac:(rewrite Esp in *; lia)); unfold ERRNO_IV;
        cbn [outside]; split; [lia| exact I]]. }
    assert (FRs4 : rw_cells bsegs m4 (bv_unsigned sp + -104) (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (rw_cells_agree bsegs m3 m4 _ _ FRs3); intros x Hx; eapply Labove; [exact Hfr4| rewrite Esp; lia
      | pose proof (zw_errno_lo Σc m3 (bv_unsigned x) HART3 ltac:(rewrite Esp in *; lia)); unfold ERRNO_IV;
        cbn [outside]; split; [lia| exact I]]. }
    clear FRt3 FRs3.
    pose proof (keep_intro _ Henv4) as Kenv4. clear Henv4.
    pose proof (keep_intro _ Hfr4) as Kfr4. clear Hfr4.
    pose proof (keep_intro _ Hfr3) as Kfr3. clear Hfr3.
    pose proof (keep_intro _ Hfields) as Kfields. clear Hfields.
    pose proof (keep_intro _ Hmem) as Kmem. clear Hmem.
    pose proof (keep_intro _ Hz) as Kz. clear Hz.
    pose proof (keep_intro _ HART4) as KART. clear HART4.
    pose proof (keep_intro _ Hrel4) as Krel. clear Hrel4.
    pose proof (keep_intro _ Hbf3) as Kbf. clear Hbf3.
    pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
    pose proof (keep_intro _ HART0) as KART0. clear HART0.
    pose proof (keep_intro _ HART3) as KART3. clear HART3.
    pose proof (keep_intro _ HenvA3) as KenvA3. clear HenvA3.
    pose proof (munch_refl [(file, file + 184)] m4) as MUs.
    pose proof (wmono_refl bsegs m4) as WMs.
    assert (Hsep' : file + 248 <= bv_unsigned sp + -160) by (unfold GZ_STATE_SIZE in Hsep; lia).
    assert (Hmi4m : mem_inv bsegs m4) by exact Hmi4. clear Hmi4.
    (* lb a1,0(s0); bnez a1: avail_in's check *)
    zw_shrd1 KART Hin MUs WMs Σ4 m4 file (file + 144) RD144.
    zw_shrd1 KART Hin MUs WMs Σ4 m4 file (file + 16) RD16.
    zstep. zstep. first [if_lit | br K1].
    (* lbu a1,0(s9); bnez a1: x.pos's check *)
    zstep. zstep. first [if_lit | br K2].
    idtac "DR-A".
    (* B: lw a1,0(s3); ld a3,0(s4); subw a1,s10,a1; sll; srl; add a2,a3,a1 *)
    zstep. try rewrite sx32_wz by lia. try rewrite Hain0. zstep. zstep. try rewrite sx32_wz by lia.
    zstep. zstep. try rewrite zx32_wzA by lia. zstep.
    idtac "DR-B".
    assert (Ea1 : (bv_swrap 32 (len - 0) mod 18446744073709551616) mod 4294967296 = len)
      by (rewrite Z.sub_0_r, swrap32_idA by lia; rewrite !Z.mod_small by lia; reflexivity).
    try rewrite Ea1.
    (* B (UBSan): slt a3,a2,a3; slti a4,a1,0; bne a4,a3 (x.pos + n overflows: the trap) *)
    assert (Hpk0 : - POS_MAX <= x_pos (g_x g4) <= gz_used g).
    { rewrite Ep4. change (x_pos (g_x g2)) with (x_pos (g_x gx)).
      pose proof Eu as E. unfold gz_used in E at 1. pose proof Hok' as Hq. unfold gz_ok in Hq.
      destruct (g_seek gx =? 0); lia. }
    pose proof Hroom as Hroom'. unfold POS_MAX in Hpk0, Hroom'.
    zstep. zstep. zstep. brf Kv1; [cbn [fst] in Kv1; utrap_close Kv1 | ].
    clear Hpk0 Hroom'.
    (* B: lbu a3,0(s9); bnez a3 (x.pos's shadow again); sd a2,0(s4) *)
    zstep. zstep. first [if_lit | br K7].
    zstep.
    idtac "DR-C".
    (* sub s5,s5,a1; beq a0,s7; bnez s5; j 0x98c6c *)
    zstep. try rewrite Ea1. try replace (len + - len) with 0 by lia. try replace (len - len) with 0 by lia.
    zstep. idtac "DR-C1". first [if_lit | br K3]. idtac "DR-C2".
    zstep. first [if_lit | br K4]. idtac "DR-C3".
    zstep.
    idtac "DR-D".
    (* add a0,s1,48; srl; add; lbu; bnez: in's check *)
    zw_shrd1 KART Hin MUs WMs Σ4 m4 file (file + 48) RD48.
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zw_shrd1 KART Hin MUs WMs Σ4 m4 file (file + 136) RD136.
    (* lbu a1,0(s2); ld a2,48(sp); bnez a1; ld a0,0(a0); sd a0,0(a2); B: mv a0,s11 (A's epilogue did it) *)
    zstep. zstep. zstep. first [if_lit | br K6].
    zstep. zstep. zstep.
    idtac "DR-WALKED".
    try rewrite Ea1 in Hhead. try rewrite Ea1 in Hzs.
    try replace (len + x_pos (g_x g4)) with (x_pos (g_x g4) + len) in Hhead by lia.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m6 end.
    unfold keep in Kenv4, Kfr4, Kfr3, Kfields, Kmem, Kz, KART, Krel, Kbf, Kenv0, KART0, KART3, KenvA3.
    pose proof (art_live_store RT AF Σ4 m4 m6 file GZ_STATE_SIZE file (file + 184) KART Hin ltac:(lia)
                  ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART6.
    destruct Kenv4 as (Henv4' & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4).
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some g4))))
      by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Hfile4; reflexivity).
    destruct (Lown c st1 m4 m6 _ (wz (bv_unsigned sp + -160)) tp lo Henv4') as [Henv6 Hf6].
    { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WMs. }
    { first [assumption | (idtac "DR-MI"; try (match goal with H : mem_inv _ ?mm |- _ => idtac "MIHYP" H mm; fail end); match goal with |- ?G => idtac "MIGOAL" G end; fail)]. }
    pose proof Kfields as Kf'. destruct Kf' as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    destruct (F1 Hsz4) as (pin & Epin & Einp).
    assert (Hrelf : gz_relA m6 file gf).
    { rewrite Hfile4.
      eapply (gz_rel_zin2 bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
               m4 m6 g4 gf nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
               nxt start skip no how eof past rst ao).
      1: exact Hsz4.
      1: exact Kfields.
      1: exact Kmem.
      1: rewrite <- Hfile4; exact Kz.
      1: exact Hdisj.
      1: exact Hrng.
      1: { eapply disj_all_keeps; [exact MUs| exact WMs|].
           unfold disj_all, zf_rest_ivs. apply Forall_cons.
           - cbn [fst snd disjoint_from]. rewrite <- Hfile4. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *.
             repeat split; try exact I; lia.
           - apply Forall_forall. intros iv Hiv.
             assert (S : disjoint_from [(addr (g_self g4), addr (g_self g4) + GZ_OFF_STRM + ZSTREAM_PUB);
                                        (addr pin, addr pin + zlen (b_data (g_in g4)))] (fst iv) (snd iv - fst iv))
               by (eapply zf_rest_sep; [exact Hsz4| exact Epin| exact Hdisj| exact Hiv]).
             cbn [disjoint_from] in S |- *. rewrite <- Hfile4 in S. unfold GZ_OFF_STRM, ZSTREAM_PUB in S.
             destruct S as (S1 & S2 & _). repeat split; try exact I; lia. }
      1: rewrite <- Hfile4; exact Hhead.
      1: { rewrite <- Hfile4. first [exact Hzs
             | (unfold zs_head, GZ_OFF_STRM; change (s_ain (g_strm gf)) with (s_ain (g_strm g4)); rewrite Hain0; exact Hzs)
             | (unfold zs_head, GZ_OFF_STRM in *; change (s_ain (g_strm gf)) with (s_ain (g_strm g4)); rewrite Hain0;
                cbn [fst snd] in *; exact Hzs)
             | (change (s_ain (g_strm gf)) with (s_ain (g_strm g4)); rewrite Hain0; exact Hzs)]. }
      1: { refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
           - intros E; exfalso; first [exact (E eq_refl) | exact (E Hain0)].
           - split; [intros _; left; split; [lia| split; [lia| first [unfold zlen; lia | apply Zlength_nonneg | apply Z.le_0_sub; lia | (unfold zlen; apply Nat2Z.is_nonneg) | lia]]] | intros Hz0; exfalso; exact (Hsz4 Hz0)]. }
      1: { pose proof Kmem as Km. destruct Km as (Hinb & _). specialize (Hinb Hsz4).
           assert (Hsep_in : file + 248 <= inp \/ inp + zlen (b_data (g_in g4)) <= file).
           { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D.
             rewrite (zf_owned_split _ _ g4 pin Hsz4 Epin) in D.
             cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
             rewrite <- Hfile4, <- Einp in D1. unfold GZ_STATE_SIZE in D1. lia. }
           eapply u8arr_transport; [exact Hinb| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
           unfold zlen in Hsep_in. repeat split; try exact I; try lia. }
      1: { intros E; exfalso; first [exact (E eq_refl) | exact (E Hain0)]. }
      all: reflexivity. }
    idtac "DR-REL".
    assert (Hxg : x_pos (g_x gx) <= gz_used g).
    { pose proof Eu as E. unfold gz_used in E at 1. pose proof Hok' as Hq. unfold gz_ok in Hq.
      destruct (g_seek gx =? 0); lia. }
    assert (Hokf : gz_ok gf).
    { apply zw_ok_src. apply zw_ok_pos; [exact Hgok4|]. rewrite Ep4. change (x_pos (g_x g2)) with (x_pos (g_x gx)).
      pose proof Hok' as Hq. unfold gz_ok in Hq. lia. }
    assert (HWf : WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σ4 len gf st1 m6
                    [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; CB 8 j32; C8 v40; C8 (wz (file + 136))]).
    { split.
      { split; [first [rewrite Edir4; exact Edir | (change (g_direct gf) with (g_direct g4); rewrite Edir4; exact Edir) | (cbn [gf]; unfold gf; cbn; rewrite Edir4; exact Edir) | (unfold gf; cbn; congruence) | congruence]|].
        split; [change (x_pos (g_x gf)) with (x_pos (g_x g4) + len); rewrite Ep4;
                change (x_pos (g_x g2)) with (x_pos (g_x gx)); lia|].
        split; [unfold gz_used in Eu, Eu4 |- *; change (x_pos (g_x gf)) with (x_pos (g_x g4) + len);
                change (g_seek gf) with (g_seek g4); change (g_skip gf) with (g_skip g4);
                change (x_pos (g_x g2)) with (x_pos (g_x gx)) in Eu4; change (g_seek g2) with (g_seek gx) in Eu4;
                change (g_skip g2) with (g_skip gx) in Eu4; lia|].
        split; [intros E; exfalso; exact (E Hain0)|].
        split; [intros _ E; exfalso; exact (E Hain0)|].
        split; [intros _ E; exfalso; exact (E Hain0)|].
        split; [eapply zw_szk; [exact Hszw| change (g_mode gf) with (g_mode g4); rewrite Emd4; reflexivity
                               | change (g_size gf) with (g_size g4); rewrite (Esz4 Hsz); reflexivity
                               | change (x_pos (g_x gf)) with (x_pos (g_x g4) + len); rewrite Ep4;
                                 change (x_pos (g_x g2)) with (x_pos (g_x gx)); lia]|].
        split.
        - intros _. unfold src_in. cbn. eauto.
        - intros Hw. pose proof (Hsw4 (proj2 Hsiw Hw)) as Hw4. unfold size_want in *. cbn in *. exact Hw4. }
      split; [exact (conj Henv6 (conj Htp4 (conj Hlive4 (conj Hcl4 (conj Hcf4 Hbd4)))))|].
      assert (Hfr6 : frame c st1 st1 m4 m6 sp ERRNO_IV)
        by exact (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf6 ltac:(rewrite Esp; lia) (fun x _ => I)).
      split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Kfr3
                       (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Kfr4 ltac:(rewrite Esp; lia) (fun x H => H))) Hfr6)|].
      split; [reflexivity|].
      assert (Hst4 : forall x, bv_unsigned sp + -160 <= x < bv_unsigned sp -> outside [(file, file + 184)] x)
        by (intros x Hx; cbn [outside]; split; [lia| exact I]).
      split; [first [exact FRt4 | (apply (rw_cells_agree bsegs m4 m6 _ _ FRt4); intros x Hx; apply MUs;
                                    cbn [outside]; split; [cbn in Hx; lia| exact I])]|].
      split; [first [exact FRs4 | (apply (rw_cells_agree bsegs m4 m6 _ _ FRs4); intros x Hx; apply MUs;
                                    cbn [outside]; split; [cbn in Hx; lia| exact I])]|].
      split; [exact Hfile4|]. split; [first [rewrite Efd4; exact Efd | (change (g_fd gf) with (g_fd g4); rewrite Efd4; exact Efd) | (unfold gf; cbn; congruence)]|]. split; [first [rewrite Emd4; exact Emode' | (change (g_mode gf) with (g_mode g4); rewrite Emd4; exact Emode') | (unfold gf; cbn; congruence)]|].
      split; [exact Hrelf|]. split; [exact Hokf|]. split; [exact Hfresh4|]. split; [exact Hmsg4|].
      split; [exact Hout4|].
      split; [destruct HspB as [HspB' | (Hn8 & _)]; [| exfalso; lia];
              pose proof (ubuf_bufE Σc m3 c st st1 m3 m4 sp _ Bf len buf (or_introl HspB') KART3
                            ltac:(destruct KenvA3 as (_ & _ & _ & _ & Hc & _); exact Hc) ltac:(rewrite Esp0; lia)
                            ltac:(lia) ltac:(rewrite Esp; lia) Kfr4 Kbf) as Hb4;
              apply (bytes_at_agree bsegs m4 m6 _ _ Hb4); intros x Hx; apply MUs; cbn [outside];
              unfold gz_bytes in Hx; rewrite ?length_map in Hx; unfold zlen in Ebl; split; [lia| exact I]|].
      split; [exact HART6|]. split; [assumption|].
      split; [first [assumption
               | (eapply stk_transport_disjoint; [exact Hstk4| exact MUs| exact WMs| cbn [disjoint_from];
                  unfold GZ_STATE_SIZE in *; repeat split; try exact I; lia])
               | idtac "DR-STK"; fail]|].
      split; [congruence|]. split; [congruence|].
      split; [destruct VC as (Ev & Hc0 & _); split; [congruence| split; [exact Hc0| first [assumption
                 | (refine (errno_munch m4 m6 _ Herr4 MUs WMs _); cbn [disjoint_from];
                    pose proof (zw_errno_far Σ4 m4 file GZ_STATE_SIZE KART Hin);
                    unfold GZ_STATE_SIZE in *; repeat split; try exact I; lia)
                 | idtac "DR-ERR"; fail]]]|].
      split; [exact Hcrf|].
      split; [lia| exact (live_keep_trans _ _ _ _ _ _ _ Hlkc Hlk4')]. }
    idtac "DR-WIA".
    eapply (zw_exit g gf len file Bf len len buf Σ0 Σ4); [exact Kenv0| exact Hmode| exact HWf| exact Hfc4| lia
                                                          | right; reflexivity| exact Hlo160| exact Hsp63| exact Hnz
                                                          | exact Hhi].
Qed.

(** The direct branch at 0x89054 ([len] at least [size]; DIRECT of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v): the pending input compressed
    first, if any, then the direct round at 0x89080. *)
Lemma zw_direct : forall (g : G) (len file Bf : Z) (buf : list Z) (Σ0 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (j0 j8 j16 j24 j32 j40 : list byte),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) -> ART RT Σ0 m ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 < len < 2 ^ 31 -> zlen buf = len ->
  gz_used g + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_write -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP -> ubufA cl_frames c sp Bf len -> 8 <= len -> 0 < Bf -> Bf + len < 2 ^ 63 ->
  acc bsegs m Bf len /\ rng_class RT Σ0 Bf len ->
  (length (rt_frames RT Σ0) + fk_of FGz_write <= FRAMES_MAX)%nat -> CW g (zlen buf) <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_write) <= LIVE_MAX ->
  forall (Σc : rts RT) (gh : G) (st : St) (mm : mem) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
         (ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc 0 gh st mm
    (ztcw j0 j8 j16 j24 j32 j40 file) ->
  frm0 fc -> g_size gh <> 0 -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (file + 40)) (wz (file + 144)) (wz 2147450880) (wz Bf) x6 x7 (wz (file + 136)) x9 x5 (wz len)
                 t3 t4 t5 t6)
            F (wz 0x98a94) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH else gret gops (gh, 0))
       (fun x => match x with
                 | (g2, r2) =>
                     if r2 =? -1 then gret gops (g2, 0)
                     else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                            (fun y => match y with
                                      | (g3, None) => gret gops (set_src (SrcIn 0) g3, len)
                                      | (g3, Some lft) => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0)
                                      end)
                 end)) st
    (zw_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hcomp HKC HC Hlvi Hfkc Hfkz Hfki Hnobs AF Hkeptf Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_c Hpcc pc_of gunr_munr gbind_mbind gret_mret.
  intros g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32 j40 Henv0
         Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB H8 HB0 HB1 HBrng Hfk Hcr Hlvr Σc gh st mm PMc
         mo0 cf ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 F fc HZ Hfc Hsz Hfd HM HA.
  pose proof HZ as (Hwk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & Hbf' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold GZ_OFF_STRM, zs_head in Hzs.
  assert (Hain31 : 0 <= s_ain (g_strm gh) < 2 ^ 31).
  { destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [E|Ha]; [lia|].
    destruct (Hsr Ha) as [off Eoff]. pose proof Hmem as (_ & _ & Hus & _). specialize (Hus Ha). rewrite Eoff in Hus.
    specialize (Hrr Hsz Ha). unfold in_off in Hrr. rewrite Eoff in Hrr. lia. }
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)) by (rewrite Efile; inversion Hlive; assumption).
  assert (Hb136 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136. clear SH136.
  destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Ea0|Na0].
  - (* nothing pending: on to the round *)
    rewrite Ea0. change (negb (0 =? 0)) with false. cbv iota.
    rewrite gbind_mbind, gret_mret. apply implMA_mret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (eq (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 144) ≫ 3 + 2147450880))
                           (wz file) (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (file + 40)) (wz (file + 144)) (wz 2147450880)
                           (wz Bf) x6 x7 (wz (file + 136)) x9 x5 (wz len) t3 t4 t5 t6)
                      F (wz 0x98ac0) fc None mm (seg_rom bsegs))) cf HM HA).
    { intros ms <-.
      (* B: srl s0,s3,3; add s0,s0,s4; lb a0,0(s0); bnez a0; lw a0,0(s3); beqz a0 *)
      zstep. try rewrite (Z.mod_small (file + 144) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. rewrite sx32_wz by lia. rewrite Ea0. zstep. first [if_lit | br K2].
      apply evt_done. reflexivity. }
    intros ms' c' <- HA1.
    exact (zw_dround g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32
             j40 Henv0 Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB H8 HB0 HB1 HBrng Hfk Hcr Hlvr
             gfuel Σc gh st mm PMc mo0 c' ra' t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 F fc HZ Hfc Hsz
             Ea0 Hfd HM HA1).
  - (* gz_comp(state, Z_NO_FLUSH) first *)
    rewrite (proj2 (Z.eqb_neq _ 0) Na0). change (negb false) with true. cbv iota. rewrite gbind_mbind.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (eq (entry_st (wz 0x98ab8) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2
                     (wz ((file + 144) ≫ 3 + 2147450880)) (wz file) (wz file) (wz 0) a2 a3 a4 a5 a6 a7 (wz (file + 40))
                     (wz (file + 144)) (wz 2147450880) (wz Bf) x6 x7 (wz (file + 136)) x9 x5 (wz len) t3 t4 t5 t6 F fc
                     0x9a984 mm)) cf HM HA).
    { intros ms <-.
      zstep. try rewrite (Z.mod_small (file + 144) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. rewrite sx32_wz by lia. zstep. br K2.
      (* mv a0,s1; li a1,0; jal gz_comp *)
      zstep. zstep. zstep.
      apply evt_done. reflexivity. }
    intros ms' c' <- HA1.
    pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
    assert (Hlo160 : lo + 160 <= bv_unsigned sp) by (unfold RT_STACK in Hstk_rt; lia).
    eapply (zw_callc g gh file Bf 0 buf Σ0 Σc sp gp tp _ c s st m mm lo _ 0x98ab8 _ _ PMc mo0 c');
      [exact HZ| lia| exact Hfc| lia| exact Hsz| exact Hwr| exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hsp0
      | exact Htop| rewrite Ebl; exact HspB| exact Hfk| exact Hcr| exact Hlvr| exact Hfd| exact HM| exact HA1|].
    intros Σ3 g3 st1 m1 cf3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc3 HZ3 Hfc3 Hain3 Esz3 HA3.
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    pose proof (asta_pin RT Σ3 _ _ cf3 HA3) as HA3p.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
              (eq (MS (mkR (wz 0x98ab8) (wz (bv_unsigned sp + -160)) gp tp u0 u1 u2 (wz ((file + 144) ≫ 3 + 2147450880))
                           (wz file) (wz 0) (wz (-1)) b2 b3 b4 b5 b6 b7 (wz (file + 40)) (wz (file + 144))
                           (wz 2147450880) (wz Bf) x6 x7 (wz (file + 136)) x9 x5 (wz len) u3 u4 u5 u6)
                      F3 (wz 0x98ac0) fc3 None m1 (seg_rom bsegs))) cf3 mat_stable_true HA3p).
    { intros ms <-.
      replace (ret_pc (wz 0x98ab8)) with (wz 0x98ab8) by (apply bv_eq; vm_compute; reflexivity).
      rewrite gzw_wz.
      (* li a1,-1; beq a0,a1: 0 back *)
      zstep. zstep. first [if_lit | br Kr].
      apply evt_done. reflexivity. }
    intros ms' c'' <- HA4.
    exact (zw_dround g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32
             j40 Henv0 Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB H8 HB0 HB1 HBrng Hfk Hcr Hlvr
             gfuel Σ3 g3 st1 m1 (fun _ => True) (cfg_model cf3) c'' (wz 0x98ab8) u0 u1 u2 (wz 0) (wz (-1)) b2 b3 b4 b5 b6
             b7 x5 x6 x7 x9 u3 u4 u5 u6 F3 fc3 HZ3 Hfc3 ltac:(rewrite Esz3; exact Hsz) Hain3 fdfs_only_true
             mat_stable_true HA4).
Qed.

Hypothesis Hmemcpy : memcpy_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.

(** The copy loop (COPY of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v): a round to memcpy, memcpy (a pure callee, through __asan_memcpy), the
    round's stores, then [len] or gz_comp and the next round. *)
Lemma zw_cloop : forall (g : G) (len file Bf : Z) (buf : list Z) (Σ0 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z) (v0 v8 : word),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) -> ART RT Σ0 m ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 < len < 2 ^ 31 -> zlen buf = len ->
  gz_used g + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_write -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP -> ubufA cl_frames c sp Bf len -> 0 < Bf -> Bf + len < 2 ^ 63 ->
  acc bsegs m Bf len /\ rng_class RT Σ0 Bf len ->
  (length (rt_frames RT Σ0) + fk_of FGz_write <= FRAMES_MAX)%nat -> CW g (zlen buf) <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_write) <= LIVE_MAX ->
  forall n (Σc : rts RT) (gh : G) (st : St) (mm : mem) (d : Z) (PMc : Model -> Prop) (mo0 : Model) (cf : config) ms,
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc d gh st mm
    (wtc v0 v8 len file) ->
  g_size gh <> 0 -> 0 <= d < len -> fdfs_only PMc -> mat_stable PMc ->
  zwh sp gp tp file Bf len d mm ms -> ASTA RT Σc (pin PMc mo0) (eq ms) cf ->
  implMA bsegs node nstep obsF (gz_wbuf_loop gops gfuel n gh (skipn (Z.to_nat d) buf) (len - d)) st
    (fun x st' cf' => implMA bsegs node nstep obsF
                        (gret gops (fst x, match snd x with
                                           | None => len
                                           | Some lft => if negb (g_again (fst x) =? 0) then len - lft else 0
                                           end)) st'
                        (zw_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf') cf.
Proof using Hmemcpy Hcomp Hphi HKC HC Hlvi Hfkc Hfkz Hfki Hnobs AF Hkeptf Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_m Hstk_c Hpcm Hpcc cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  intros g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo v0 v8 Henv0 Hmode Hwr HART0
         Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB HB0 HB1 HBrng Hfk Hcr Hlvr.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Hlo160 : lo + 160 <= bv_unsigned sp) by (unfold RT_STACK in Hstk_rt; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  induction n as [|n IH]; intros Σc gh st mm d PMc mo0 cf ms HZ Hsz Hd Hfd HM Hlh HA.
  { cbn [gz_wbuf_loop]. rewrite gunr_munr. apply implMA_unr. }
  destruct Hlh as (ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s8v & s6v & t3 & t4 & t5 & t6 & F & fc
                   & -> & Hfc).
  rewrite zw_wbuf_S, gbind_mbind.
  (* to memcpy's entry *)
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf HM HA).
  { intros ms <-.
    exact (zw_cpre g gh len file Bf d buf Σ0 Σc sp gp tp _ c s st m mm lo v0 v8 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8v
             s6v t3 t4 t5 t6 F fc HZ Hsz Hd ltac:(lia) Hnz Hhi Hsep Hlo160 Hsp63 HspB Ebl). }
  intros ms1 c1 (mm1 & q & a3v & Eq & -> & Hni1 & HZ1) HA1.
  pose proof HZ1 as (Hwk1 & (Henv1 & Htp1 & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1' & Htcs1 & FRt1 & FRs1 & Efile1 & Efd1
                     & Emode1 & Hrel1 & Hok1 & Hfresh1 & Hmsg1 & Houtk1 & Hbf1 & HART1 & Hmi1 & Hstk1 & Efr1 & Esp01 & VC1 & Hcrc1
                     & Hlvc1 & Hlkc1).
  pose proof Hwk1 as (Edir1 & Ep1 & Eu1 & Hsr1 & Hrr1 & Hfl1 & Hszw1 & Hsiw1).
  pose proof Hstk1 as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  assert (Esz1 : g_size (zw_g1 gh) = g_size gh) by (unfold zw_g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
  assert (Ein1 : g_in (zw_g1 gh) = g_in gh) by (unfold zw_g1; destruct (s_ain (g_strm gh) =? 0); reflexivity).
  pose proof Hok1 as Hok1'. gz_ok_parts Hok1'.
  pose proof Hrel1 as Hrel1'.
  destruct Hrel1' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct Hfields as (F1 & _). destruct (F1 ltac:(rewrite Esz1; exact Hsz)) as (pin & Epin & Einp).
  rewrite Ein1, Eq in Epin. injection Epin as Epin. subst pin.
  set (g1 := zw_g1 gh) in *.
  set (have := zw_have gh) in *.
  set (copy := zw_copy gh (len - d)) in *.
  set (bs := lsub (skipn (Z.to_nat d) buf) 0 copy) in *.
  set (data := b_data (g_in g1)) in *.
  assert (Hdl : zlen data = 2 * g_size gh)
    by (unfold data; rewrite (Hinlen ltac:(rewrite Esz1; exact Hsz)), Esz1, Emode1; reflexivity).
  assert (Hoff0 : s_ain (g_strm g1) = 0 -> in_off g1 = 0).
  { intros E0. unfold g1, zw_g1 in E0 |- *. destruct (s_ain (g_strm gh) =? 0) eqn:Ea; [reflexivity|].
    apply Z.eqb_neq in Ea. exfalso. exact (Ea E0). }
  assert (Hoff1 : 0 <= in_off g1).
  { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|E0]; [rewrite (Hoff0 E0); lia|].
    destruct (Hsr1 E0) as [o Eo]. pose proof Hmem as (_ & _ & Hus & _). specialize (Hus E0). rewrite Eo in Hus.
    unfold in_off. rewrite Eo. lia. }
  assert (Hhv : 0 <= have <= g_size gh).
  { unfold have, zw_have. fold g1. destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [E0|E0].
    - rewrite (Hoff0 E0), E0. lia.
    - specialize (Hrr1 ltac:(rewrite Esz1; exact Hsz) E0). rewrite Esz1 in Hrr1. lia. }
  assert (Hcp : 0 <= copy <= len - d /\ copy <= g_size gh - have).
  { unfold copy, zw_copy. fold g1 have. rewrite Esz1.
    destruct (Z.min_spec (g_size gh - have) (len - d)) as [[E1 E2]|[E1 E2]]; rewrite E2; lia. }
  assert (Ebs : zlen bs = copy).
  { unfold bs, lsub, zlen. rewrite length_firstn, !length_skipn. change (Z.to_nat 0) with 0%nat.
    pose proof Ebl as Ebl'. unfold zlen in Ebl'. lia. }
  (* in's bytes from [have] on, for memcpy *)
  pose proof Hmem as Hm. destruct Hm as (Hinm & _). specialize (Hinm ltac:(rewrite Esz1; exact Hsz)). fold data in Hinm.
  rewrite <- (firstn_skipn (Z.to_nat have) data) in Hinm.
  unfold gz_bytes in Hinm. rewrite map_app in Hinm. apply u8arr_appA in Hinm. destruct Hinm as [_ HinR].
  rewrite length_map, length_firstn in HinR.
  replace (inp + Z.of_nat (Init.Nat.min (Z.to_nat have) (length data))) with (inp + have) in HinR
    by (unfold zlen in Hdl; lia).
  rewrite <- (firstn_skipn (Z.to_nat copy) (skipn (Z.to_nat have) data)) in HinR.
  rewrite map_app in HinR. apply u8arr_appA in HinR. destruct HinR as [HinB _].
  set (old := map (Z_to_bv 8) (firstn (Z.to_nat copy) (skipn (Z.to_nat have) data))) in *.
  assert (Eold : Z.of_nat (length old) = zlen bs).
  { rewrite Ebs. unfold old. rewrite length_map, length_firstn, length_skipn. unfold zlen in Hdl. lia. }
  assert (Eowng1 : owned (Some g1) = [(g_self g1, GZ_STATE_SIZE)] ++ (q, zlen data) :: zf_rest dblocks iblocks g1).
  { change (owned (Some g1)) with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g1).
    rewrite (zf_owned_split _ _ g1 q ltac:(rewrite Esz1; exact Hsz) ltac:(rewrite Ein1; exact Eq)). reflexivity. }
  assert (Hinlive : In (addr q, zlen data) (rt_live RT Σc)).
  { pose proof Hlive1 as L. rewrite Eowng1 in L. exact (Forall_inv (Forall_inv_tail L)). }
  pose proof (af_acc_live RT AF Σc mm1 _ _ HART1 Hinlive) as (_ & HaccIn).
  pose proof (af_live_range RT AF Σc mm1 _ _ HART1 Hinlive) as (Hq0 & Hqe & _).
  (* memcpy(in + have, buf + d, copy) *)
  pose proof (Hmemcpy [(g_self g1, GZ_STATE_SIZE)] (zf_rest dblocks iblocks g1) q (zlen data) have (Bf + d) bs old
                ltac:(lia) ltac:(rewrite Ebs; lia) Eold) as HMc.
  unfold call_contract_A in HMc. rewrite Hpcm in HMc.
  eapply (implMA_pure_seq nstep Hnobs tt st).
  { apply (HMc (wz 0x989f0) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 (wz ((file + 136) ≫ 3 + 2147450880)) (wz file)
               (wz (addr q + have)) (wz (Bf + d)) (wz copy) a3v a4 a5 a6 a7 (wz ((file + 48) ≫ 3 + 2147450880))
               (wz (file + 144)) s8v (wz (Bf + d)) (wz (file + 136)) (wz (file + 16)) (wz copy)
               (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 16) ≫ 3 + 2147450880)) (wz (len - d))
               t3 t4 t5 t6 F fc mm1 c st lo Σc (WalkB.pin PMc mo0) c1).
    - rewrite <- Eowng1. split; [exact Henv1| split; [exact Htp1| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]].
    - split; [reflexivity|]. split; [reflexivity|]. split; [rewrite Ebs; reflexivity|].
      split; [lia|]. split; [lia|].
      split; [rewrite <- Einp; exact HinB|].
      split; [exact (bytes_at_lsubA mm1 Bf buf d copy Hbf1 ltac:(lia) ltac:(lia) ltac:(rewrite Ebl; lia))|].
      split; [pose proof HspB as [HspB' | (Hn8 & f & fk & Hinf & Hf1 & Hf2)];
                [right; rewrite Ebs; lia
                | destruct (fbuf_loc Σc mm1 c f fk HART1 Hcf1 Hinf) as (_ & _ & Ap);
                  destruct (Ap _ _ Hinlive) as [A1|A1]; [left| right]; rewrite Ebs; lia]|].
      (* the source is the caller's buffer, above gz_write's frame or in a client frame, and below the user top *)
      split; [destruct HspB as [HspB' | (Hn8 & f & fk & Hinf & Hf1 & Hf2)];
                [left; rewrite Esp; lia| right; right; exists f, fk; split; [exact Hinf| rewrite Ebs; lia]]|].
      assert (Hne : gz_bytes buf <> []).
      { unfold gz_bytes. destruct buf; [unfold zlen in Ebl; cbn in Ebl; lia| discriminate]. }
      pose proof (bytes_at_below bsegs mm1 Bf _ Hmi1 Hbf1 Hne) as HB. unfold gz_bytes in HB. rewrite length_map in HB.
      change (Z.of_nat (length buf)) with (zlen buf) in HB. unfold UTOP in HB. rewrite Ebs. lia.
    - cbv beta. constructor; [| constructor; [| constructor]]; cbv beta iota; intros Hn; rewrite Ebs in Hn |- *.
      + split.
        * intros i Hi. replace (addr q + have + i) with (addr q + (have + i)) by lia. apply HaccIn. lia.
        * left. exists (addr q), (zlen data). split; [exact Hinlive| lia].
      + exact (ubuf_mid c s st Σ0 Σc m mm1 sp Bf len (Bf + d) copy HspB HART0 HART1 Esp01 (proj1 VC1) ltac:(lia)
                 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (proj1 HBrng) (proj2 HBrng) Hfr1' Hcf1).
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 HM).
    - exact HART1.
    - split; [rewrite Esp; exact Hstk1|]. split; [rewrite Esp01; exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK in *; lia|]. split; [rewrite Esp; lia|].
      rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - destruct VC1 as [Ev Hc0]. rewrite Esp, (rt_ceil_vsh RT Σ0 Σc Ev). lia.
    - rewrite Efr1. lia.
    - eapply cr_rt; [| | exact Hcrc1]; [| lia].
      pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g1 ltac:(lia) ltac:(lia)).
      assert (0 <= (C + KC) * (zlen buf - d)) by (apply Z.mul_nonneg_nonneg; lia). lia.
    - lia.
    - exact HA1. }
  intros c2 (Σ2 & HA2 & Hfr2' & Hcr2' & Hsp02' & Hvsh2' & Hlv2' & Hlk2').
  (* memcpy's return: the round's stores, then the exit or gz_comp *)
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model c2) _ _ c2 mat_stable_true
            (asta_pin RT Σ2 _ _ c2 HA2)).
  { intros ms (Hpost & Haft).
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & (Henv2 & _ & Hlive2 & Hcl2 & Hcf2 & Hbd2) & Hfr2 & Hkp2 & (Ea0 & Hcp2)).
    destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp in Hstk2. cbn [ms_mem] in HART2, Hmi2, Hstk2.
    rewrite <- Eowng1 in Henv2, Hlive2, Hbd2. cbv beta in Hlk2'. rewrite <- Eowng1 in Hlk2'. rewrite Ebs in Hkp2.
    exact (zw_cpost g gh len file Bf d buf Σ0 Σc Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm1 m2 lo
             v0 v8 q u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s8v u3 u4 u5 u6 FF2 fc2 Henv0 Hmode Hroom HZ1 Hsz Hd ltac:(lia) Ebl
             Hnz Hhi Hsep Hlo160 Hsp63 Hsp0 Htop HspB HB0 HB1 Eq Hni1 Henv2 Hlive2 Hcl2 Hcf2 Hbd2 Hfr2 Hkp2 Hcp2 HART2 Hmi2
             Hstk2 Hfr2' Hsp02' Hvsh2' ltac:(lia) ltac:(lia) Hlk2'
             (errno_frameW _ _ _ _ _ _ Hfr2 (proj2 (proj2 VC1))) Hfc2). }
  intros ms3 c3 [(E0 & Hpost3) | (N0 & m3 & w0 & w1 & w2 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F3 & fc3
                                   & -> & Hfc3 & HZ3)] HA3.
  - (* all of buf in: len *)
    assert (E0' : len - d - copy = 0) by exact E0.
    first [rewrite (proj2 (Z.eqb_eq _ 0) E0)| rewrite (proj2 (Z.eqb_eq _ 0) E0')].
    change (negb true) with false. cbv iota.
    rewrite gret_mret. apply implMA_mret_bind. cbv beta iota.
    change (0 =? -1) with false.
    try first [rewrite (proj2 (Z.eqb_eq _ 0) E0')| rewrite (proj2 (Z.eqb_eq _ 0) E0)]. cbv iota. rewrite gret_mret.
    apply (implMA_retF nstep). cbv beta iota. cbn [fst snd]. rewrite gret_mret.
    eapply (zw_retS g (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)) len file len Σ0 Σ2);
      [rewrite Hfr2'; exact Efr1| rewrite Hsp02'; exact Esp01| rewrite Hvsh2'; exact (proj1 VC1)| | lia| | exact mat_stable_true| exact HA3
      | intros ms <-; apply evt_done; exact Hpost3].
    { (* the last copy moved the rest of [buf] into the pending input *)
      assert (HW : Phi (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)) + (C + KC) * (len - d - copy)
                   <= Phi g1 + (C + KC) * (len - d)).
      { (* copy is not 0 here (all of buf is in), so only the pending input's step is left *)
        apply (cr_move C KC phi HC HKC g1 _ 0 copy); [lia | lia | try reflexivity | try reflexivity | try reflexivity | try reflexivity | lia].
        change (s_ain (g_strm (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)))) with (s_ain (g_strm g1) + copy). lia. }
      rewrite E0', Z.mul_0_r, Z.add_0_r in HW. rewrite Ebl in Hcrc1. lia. }
    cbv beta in Hlk2'. rewrite <- Eowng1 in Hlk2'.
    assert (Eog : owned (Some (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d))) = owned (Some g1)).
    { change (owned (Some (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d))))
        with ((g_self g1, GZ_STATE_SIZE) :: gz_owned dblocks iblocks (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d))).
      rewrite (zf_owned_split _ _ (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)) q
                 ltac:(change (g_size (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d))) with (g_size g1); rewrite Esz1;
                       exact Hsz)
                 ltac:(change (b_ptr (g_in (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)))) with (b_ptr (g_in g1));
                       rewrite Ein1; exact Eq)).
      rewrite Eowng1. change (b_data (g_in (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)))) with (lput data have bs).
      rewrite lput_lenA by (rewrite ?Ebs; lia). reflexivity. }
    rewrite Eog. exact (live_keep_trans _ _ _ _ _ _ _ Hlkc1 Hlk2').
  - (* in full: gz_comp, then the next round *)
    assert (N0' : len - d - copy <> 0) by exact N0.
    first [rewrite (proj2 (Z.eqb_neq _ 0) N0)| rewrite (proj2 (Z.eqb_neq _ 0) N0')].
    change (negb false) with true. cbv iota.
    pose proof HZ3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hok3 & _).
    pose proof Hok3 as Hok3'. gz_ok_parts Hok3'.
    eapply (zw_callc g (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)) file Bf (d + copy) buf Σ0 Σ2 sp gp tp _ c s st m
              m3 lo _ 0x98a58 _ _ (fun _ => True) (cfg_model c2) c3);
      [exact HZ3| lia| exact Hfc3| | | exact Hwr| exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hsp0| exact Htop
      | rewrite Ebl; exact HspB| exact Hfk| exact Hcr| exact Hlvr| exact fdfs_only_true| exact mat_stable_true
      | exact HA3|].
    { change (s_ain (g_strm (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d)))) with (s_ain (g_strm g1) + copy).
      (* with nothing pending the copy starts at in's start, so it moves at least a byte *)
      assert (Hcp1 : s_ain (g_strm g1) = 0 -> 1 <= copy).
      { intros E0. unfold copy, zw_copy. fold g1. unfold zw_have. fold g1. rewrite (Hoff0 E0), E0, Esz1. clear - Hsz Hhv Hd; lia. }
      unfold have, zw_have in Hcp. fold g1 in Hcp. clear - Hcp1 Hain Hcp Hoff1 Hsize Esz1; lia. }
    { change (g_size (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d))) with (g_size g1). rewrite Esz1. exact Hsz. }
    intros Σ4 g4 st4 m4 cf4 y0 y1 y2 f1 f2 f3 f4 f5 f6 f7 y3 y4 y5 y6 FF4 fc4 HZ4 Hfc4 Hain4 Esz4 HA4.
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    try first [rewrite (proj2 (Z.eqb_neq _ 0) N0')| rewrite (proj2 (Z.eqb_neq _ 0) N0)]. cbv iota.
    (* back to the loop head *)
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
              (zwh sp gp tp file Bf len (d + copy) m4) cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HA4)).
    { intros ms <-.
      replace (ret_pc (wz 0x98a58)) with (wz 0x98a58) by (apply bv_eq; vm_compute; reflexivity).
      rewrite gzw_wz.
      (* B: mv s5,s4; mv s8,s6; li a1,-1; bne a0,a1 (A: mv s8,s5; li a1,-1; bne a0,a1) *)
      zstep. zstep. zstep. zstep. first [if_lit | br Kr].
      apply evt_done. do 20 eexists. split; [reflexivity| exact Hfc4]. }
    intros ms' c'' Hlh' HA'.
    try change (zw_copy gh (len - d)) with copy.
    replace (skipn (Z.to_nat copy) (skipn (Z.to_nat d) buf)) with (skipn (Z.to_nat (d + copy)) buf)
      by (rewrite skipn_skipn; f_equal; lia).
    replace (len - d - copy) with (len - (d + copy)) by lia.
    eapply (IH Σ4 g4 st4 m4 (d + copy) (fun _ => True) (cfg_model cf4) c'' ms');
      [exact HZ4| | clear - Hd Hcp N0'; lia| exact fdfs_only_true| exact mat_stable_true| exact Hlh'| exact HA'].
    rewrite Esz4. change (g_size (zw_g2 gh (skipn (Z.to_nat d) buf) (len - d))) with (g_size g1). rewrite Esz1.
    exact Hsz.
Qed.

(** gz_write's body after the seek. *)
Definition zw_mr (buf : list Z) (len : Z) (gh : G) : @M St (G * Z) :=
  if len <? g_size gh then
    gbind gops (gz_wbuf_loop gops gfuel gfuel gh buf len)
      (fun x => match x with
                | (g2, fl) => gret gops (g2, match fl with
                                            | None => len
                                            | Some lft => if negb (g_again g2 =? 0) then len - lft else 0
                                            end)
                end)
  else
    gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH else gret gops (gh, 0))
      (fun x => match x with
                | (g2, r2) =>
                    if r2 =? -1 then gret gops (g2, 0)
                    else gbind gops (gz_wdir_loop gops gfuel gfuel (set_src (SrcUser buf 0) g2) len)
                           (fun y => match y with
                                     | (g3, None) => gret gops (set_src (SrcIn 0) g3, len)
                                     | (g3, Some lft) => gret gops (g3, if negb (g_again g3 =? 0) then len - lft else 0)
                                     end)
                end).

(** At 0x8927c, the seek done (ENTRY of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v): a small write copied (the loop's setup, then the loop), a large
    one direct. *)
Lemma zw_main : forall (g : G) (len file Bf : Z) (buf : list Z) (Σ0 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (j0 j8 j16 j24 j32 j40 : list byte),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) -> ART RT Σ0 m ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 < len < 2 ^ 31 -> zlen buf = len ->
  gz_used g + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_write -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP -> ubufA cl_frames c sp Bf len -> 0 < Bf -> Bf + len < 2 ^ 63 ->
  acc bsegs m Bf len /\ rng_class RT Σ0 Bf len ->
  (length (rt_frames RT Σ0) + fk_of FGz_write <= FRAMES_MAX)%nat -> CW g (zlen buf) <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_write) <= LIVE_MAX ->
  forall (Σc : rts RT) (gh : G) (st : St) (mm : mem) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
         (ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x3 x5 x6 x7 x8 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word)
         (fc : bv 32),
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc 0 gh st mm
    (ztcw j0 j8 j16 j24 j32 j40 file) ->
  frm0 fc -> g_size gh <> 0 -> 8 <= g_size gh -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (file + 40)) x3 (wz 2147450880) (wz Bf) x6 x7 x8 x9 x5 (wz len) t3 t4 t5 t6)
            F (wz 0x988c4) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (zw_mr buf len gh) st
    (zw_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hmemcpy Hcomp Hphi HKC HC Hlvi Hfkc Hfkz Hfki Hnobs AF Hkeptf Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_m Hstk_c Hpcm Hpcc cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  intros g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32 j40 Henv0
         Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB HB0 HB1 HBrng Hfk Hcr Hlvr Σc gh st mm PMc mo0
         cf ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x3 x5 x6 x7 x8 x9 t3 t4 t5 t6 F fc HZ Hfc Hsz H8g Hfd HM HA.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Hlo160 : lo + 160 <= bv_unsigned sp) by (unfold RT_STACK in Hstk_rt; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  pose proof HZ as (_ & (_ & _ & Hlive & _) & _ & _ & FRt & _ & Efile & _ & _ & Hrel' & Hok' & _ & _ & _ & _ & HART & _).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  unfold ztcw in FRt.
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)) by (rewrite Efile; inversion Hlive; assumption).
  assert (Hb40 : 0 <= (file + 40) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 40) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 40) 8 ltac:(lia)); lia) ltac:(lia)) as SH40.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH40 ltac:(cbn; lia)) as RD40.
  rewrite Z.add_0_r in RD40. cbn [firstn skipn] in RD40. clear SH40.
  unfold zw_mr.
  destruct (Z_lt_ge_dec len (g_size gh)) as [Hls|Hge].
  - (* len below size: copied into [in] *)
    rewrite (proj2 (Z.ltb_lt _ _) Hls). rewrite gbind_mbind.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (fun ms => exists (mm' : mem) (v0 v8 : word), zwh sp gp tp file Bf len 0 mm' ms
                 /\ WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc 0 gh st mm'
                      (wtc v0 v8 len file)) cf HM HA).
    { intros ms <-.
      (* B: ld a0,40(sp); lb a0,0(a0); bnez a0; lwu a0,40(s1); add s8,s1,136; add s3,s1,144; bgeu s11,a0 *)
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. rewrite zx32_wzA by lia. zstep. zstep. zstep. br K2.
      exact (zw_csetup g gh len file Bf buf Σ0 Σc sp gp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s st m mm
               lo j0 j8 j16 j24 j32 j40 ra' t0 t1 t2 x0
               (wz (g_size gh)) a1 a2 a3 a4 a5 a6 a7 x5 x6 x7 x9 t3 t4 t5 t6 F fc Henv0 eq_refl HZ Hnz Hhi Hsep
               Hlo160 Hsp63 Hsp0 Htop HspB Ebl ltac:(lia) Hfc). }
    intros ms' c' (mm' & v0 & v8 & Hlh & HW) HA'.
    pose proof (zw_cloop g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo v0 v8 Henv0
                  Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB HB0 HB1 HBrng Hfk Hcr Hlvr gfuel Σc gh
                  st mm' 0 PMc mo0 c' ms' HW Hsz ltac:(lia) Hfd HM Hlh HA') as HC0.
    idtac "ZM-C0". rewrite Z.sub_0_r in HC0. change (skipn (Z.to_nat 0) buf) with buf in HC0.
    apply (implMA_bindK nstep Hnobs).
    eapply implMA_mono; [exact HC0|].
    intros [g2 fl] s' c'' HQ. idtac "ZM-MONO". cbv beta iota. exact HQ.
  - (* len at least size: direct *)
    rewrite (proj2 (Z.ltb_ge len (g_size gh)) ltac:(lia)). cbv iota.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (eq (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 (wz file) (wz (g_size gh))
                           a1 a2 a3 a4 a5 a6 a7 (wz (file + 40)) (wz (file + 144)) (wz 2147450880) (wz Bf) x6 x7
                           (wz (file + 136)) x9 x5 (wz len) t3 t4 t5 t6)
                      F (wz 0x98a94) fc None mm (seg_rom bsegs))) cf HM HA).
    { intros ms <-.
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. rewrite zx32_wzA by lia. zstep. zstep. zstep. br K2.
      apply evt_done. reflexivity. }
    intros ms' c' <- HA'. idtac "ZM-DIR".
    exact (zw_direct g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32
             j40 Henv0 Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB ltac:(clear - H8g Hge; lia) HB0
             HB1 HBrng Hfk Hcr Hlvr Σc gh st mm PMc mo0 c' ra' t0 t1 t2 x0 (wz (g_size gh)) a1 a2 a3 a4 a5 a6 a7 x5 x6 x7
             x9 t3 t4 t5 t6 F fc HZ Hfc Hsz Hfd HM HA').
Qed.

Hypothesis Hzero : gz_zero_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.

(** At 0x88e9c, the buffers allocated (SEEK of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzP/GzWriteP.v): a pending seek cleared and its zeros written
    (gz_zero(state, skip), which cannot fail then), then the body at 0x88eec. *)
Lemma gz_ok_skipA : forall g : G, gz_ok g -> 0 <= g_skip g < 2 ^ 63.
Proof using. intros g H. unfold gz_ok in H. tauto. Qed.

Lemma zw_seek : forall (g : G) (len file Bf : Z) (buf : list Z) (Σ0 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (j0 j8 j16 j24 j32 j40 : list byte),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) -> ART RT Σ0 m ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 < len < 2 ^ 31 -> zlen buf = len ->
  gz_used g + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_write -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP -> ubufA cl_frames c sp Bf len -> 0 < Bf -> Bf + len < 2 ^ 63 ->
  acc bsegs m Bf len /\ rng_class RT Σ0 Bf len ->
  (length (rt_frames RT Σ0) + fk_of FGz_write <= FRAMES_MAX)%nat -> CW g (zlen buf) <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGz_write) <= LIVE_MAX ->
  forall (Σc : rts RT) (gh : G) (st : St) (mm : mem) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
         (ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x3 x5 x6 x7 x8 x9 t3 t4 t5 t6 : word) (F : bvmap 5 word)
         (fc : bv 32),
  WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σc 0 gh st mm
    (ztcw j0 j8 j16 j24 j32 j40 file) ->
  frm0 fc -> g_size gh <> 0 -> 8 <= g_size gh -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (file + 40)) x3 (wz 2147450880) (wz Bf) x6 x7 x8 x9 x5 (wz len) t3 t4 t5 t6)
            F (wz 0x98898) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (gz_seek_pending gops gfuel gh)
       (fun x => match x with (g1, r1) => if r1 =? -1 then gret gops (g1, 0) else zw_mr buf len g1 end)) st
    (zw_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hzero Hmemcpy Hcomp Hphi HKC HC Hlvi Hfkc Hfkz Hfki Hnobs AF Hkeptf Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_m Hstk_c Hstk_z Hpcm Hpcc Hpcz cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "START-zw_seek".
  intros g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32 j40 Henv0
         Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB HB0 HB1 HBrng Hfk Hcr Hlvr Σc gh st mm PMc
         mo0 cf ra' t0 t1 t2 x0 a0 a1 a2 a3 a4 a5 a6 a7 x3 x5 x6 x7 x8 x9 t3 t4 t5 t6 F fc HZ Hfc Hsz H8g Hfd HM HA.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  unfold RT_STACK in Hstk_rt. assert (Hlo160 : lo + 160 <= bv_unsigned sp) by lia.
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  pose proof HZ as (Hwk & Henv' & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & Hbf' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Henv' as (_ & _ & Hlive & _).
  pose proof Hwk as (Edir & Ep & Eu & Hsr & Hrr & Hfl & Hszw & Hsiw).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  pose proof Hfields as (_ & _ & _ & _ & _ & Eskip & _). subst skip.
  assert (Ewsk : bv_unsigned (wz (g_skip gh)) = g_skip gh) by (apply unsigned_lit; lia).
  idtac "SK-PRE".
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)) by (rewrite Efile; inversion Hlive; assumption).
  assert (Hb112 : 0 <= (file + 112) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 112) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH112.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH112 ltac:(cbn; lia)) as RD112.
  rewrite Z.add_0_r in RD112. cbn [firstn skipn] in RD112. clear SH112.
  unfold gz_seek_pending.
  destruct (Z.eq_dec (g_skip gh) 0) as [Es0|Es].
  - (* no seek pending *)
    rewrite Es0. change (negb (0 =? 0)) with false. cbv iota.
    rewrite gbind_mbind, gret_mret. apply implMA_mret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (fun ms => exists a0v a1v : word,
                 ms = MS (mkR ra' (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 (wz file) a0v a1v a2 a3 a4 a5 a6 a7
                           (wz (file + 40)) x3 (wz 2147450880) (wz Bf) x6 x7 x8 x9 x5 (wz len) t3 t4 t5 t6)
                      F (wz 0x988c4) fc None mm (seg_rom bsegs)) cf HM HA).
    { intros ms <-.
      (* B: add a0,s1,112; srl a1,a0,3; add a1,a1,s4; lbu a1,0(a1); bnez a1; ld a0,0(a0); beqz a0 *)
      zstep. zstep. try rewrite (Z.mod_small (file + 112) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. idtac "SK0-LD". zstep. br K2. idtac "SK0-BR".
      all: first [apply evt_done; do 2 eexists; reflexivity | idtac "SK0-DONE-FAIL"; fail]. }
    intros ms' c' (a0v & a1v & ->) HA'.
    exact (zw_main g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32 j40
             Henv0 Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB HB0 HB1 HBrng Hfk Hcr Hlvr Σc gh st
             mm PMc mo0 c' ra' t0 t1 t2 x0 a0v a1v a2 a3 a4 a5 a6 a7 x3 x5 x6 x7 x8 x9 t3 t4 t5 t6 F fc HZ Hfc Hsz H8g
             Hfd HM HA').
  - (* skip <> 0: gz_zero(state) *)
    rewrite (proj2 (Z.eqb_neq _ 0) Es). change (negb false) with true. cbv iota. rewrite gbind_mbind.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (fun ms => exists a1v : word,
                 ms = entry_st (wz 0x988bc) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 x0 (wz file)
                        (wz file) a1v a2 a3 a4 a5 a6 a7 (wz (file + 40)) x3 (wz 2147450880) (wz Bf) x6 x7 x8 x9
                        x5 (wz len) t3 t4 t5 t6 F fc 0x99320 mm) cf HM HA).
    { intros ms <-.
      zstep. zstep. try rewrite (Z.mod_small (file + 112) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. idtac "SK1-LD". zstep. br K2. idtac "SK1-BR".
      (* mv a0,s1; jal gz_zero *)
      all: zstep; zstep; idtac "SK1-JAL".
      all: first [apply evt_done; eexists; reflexivity | idtac "SK1-DONE-FAIL"; fail]. }
    intros ms' c' (a1v & ->) HA1.
    idtac "SK1-WALKED".
    assert (Hsk : 0 < g_skip gh < 2 ^ 63).
    { pose proof (gz_ok_skipA gh Hok') as Hq. clear - Hq Es. lia. }
    assert (Esk1 : g_seek gh = 1).
    { rewrite (gz_ok_seek gh Hok'). rewrite (proj2 (Z.eqb_neq _ 0) Es). reflexivity. }
    assert (Eskp : gz_skp gh = g_skip gh) by (unfold gz_skp; rewrite Esk1; reflexivity).
    assert (Eug : gz_used gh = x_pos (g_x gh) + g_skip gh) by (unfold gz_used; rewrite Esk1; reflexivity).
    assert (Hxs : x_pos (g_x gh) + g_skip gh <= POS_MAX).
    { clear - Eu Eug Hroom Hlen. lia. }
    idtac "SK1-FACTS".
    pose proof (Hzero gh file Hsk Emode' Hxs Hfresh' Hmsg' Houtk' Hsr Hrr Hsz) as HZr.
    rewrite Hpcz in HZr.
    assert (Ez : cr_zero C KC phi gh = Phi gh).
    { rewrite (gz_Phi_split C KC phi gh), Eskp. unfold cr_zero. ring. }
    assert (Hcrc0 : rt_credit RT Σ0 - CW g (zlen buf) + (cr_zero C KC phi gh + (C + KC) * (zlen buf - 0))
                    <= rt_credit RT Σc) by (rewrite Ez; exact Hcrc).
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    + exact HZr.
    + exact Henv'.
    + split.
      { split; [split; [split; [exact Efile| exact Hrel']|]| reflexivity].
        intros g' Eg'. inversion Eg'; subst g'. split; [exact Hok'| split; [lia| exact Hhi]]. }
      split; [rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr' Hwr)| exact (proj2 (proj2 VC))].
    + constructor.
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc mo0 Hfd).
    + exact (pin_mat_stable PMc mo0 HM).
    + exact HART.
    + split; [rewrite Esp; exact Hstk|]. split; [rewrite Esp0; exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
      rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + destruct VC as (Ev & Hc0 & _). rewrite Esp, (rt_ceil_vsh RT Σ0 Σc Ev). lia.
    + rewrite Efr. lia.
    + eapply cr_fit; [| | exact Hcrc0]; [apply Z.mul_nonneg_nonneg; lia| lia].
    + lia.
    + exact HA1.
    + intros [g1 r] st1 cf2 (Σ1 & HA2 & Hfr2' & Hcr2' & Hsp02' & Hvsh2' & Hlv2' & Hlk2').
      cbv beta in Hcr2'. unfold cr_back in Hcr2'. cbn [fst] in Hcr2'.
      destruct (asta_eq RT Σ1 _ _ cf2 HA2) as (ms2 & (Hpost & Haft) & HA2e).
      destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
      destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Esp in Hstk2. cbn [ms_mem fst snd] in *.
      destruct HR2 as (((Ea0 & Hgzf2) & Hfresh2 & Hmsg2 & Hout2) & Hwb2 & Eu2 & Hr2 & Edir2 & Ep2 & Ex2 & Esz2 & Hain2
                       & Hnf2 & Hain0 & Hsz02 & Herr2).
      specialize (Hnf2 Hsz). subst r b0.
      pose proof Hgzf2 as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g1 eq_refl) as [Hgok2 _].
      destruct Hwb2 as (Emd2 & Efd2 & Hsr2 & Hsi2 & Hsw2).
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      assert (HW2 : WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ0 Σ1 0 g1 st1 m2
                      (ztcw j0 j8 j16 j24 j32 j40 file)).
      idtac "SK1-POST".
      { split.
        { split; [rewrite Edir2; exact Edir|]. split; [clear - Ep Ep2; lia|].
          split; [clear - Eu Eu2 Eug; lia|].
          split; [intros E; exfalso; exact (E Hain0)|].
          split; [intros _ E; exfalso; exact (E Hain0)|].
          split; [intros _ E; exfalso; exact (E Hain0)|].
          split; [eapply zw_szk; [exact Hszw| exact Emd2| exact (Esz2 Hsz)| lia]|].
          exact (conj (fun H => Hsi2 (proj1 Hsiw H)) (fun H => Hsw2 (proj2 Hsiw H))). }
        split; [exact Henv2|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Esp; lia) (fun x H => H)))|].
        split; [exact Htcs|].
        split; [apply (rw_cells_agree bsegs mm m2 _ _ FRt); intros x Hx; eapply Labove; [exact Hfr2| rewrite Esp; lia| pose proof (zw_errno_lo Σc mm (bv_unsigned x) HART ltac:(rewrite Esp in *; lia)); unfold ERRNO_IV; cbn [outside]; split; [lia| exact I]]|].
        split; [apply (rw_cells_agree bsegs mm m2 _ _ FRs); intros x Hx; eapply Labove; [exact Hfr2| rewrite Esp; lia| pose proof (zw_errno_lo Σc mm (bv_unsigned x) HART ltac:(rewrite Esp in *; lia)); unfold ERRNO_IV; cbn [outside]; split; [lia| exact I]]|].
        split; [exact Hfile2|]. split; [rewrite Efd2; exact Efd|]. split; [rewrite Emd2; exact Emode'|].
        split; [exact Hrel2|]. split; [exact Hgok2|]. split; [exact Hfresh2|]. split; [exact Hmsg2|].
        split; [exact Hout2|].
        split; [exact (ubuf_bufE Σc mm c st st1 mm m2 sp _ Bf len buf HspB HART ltac:(destruct Henv' as (_ & _ & _ & _ & Hcf & _); exact Hcf) ltac:(rewrite Esp0; lia) ltac:(lia) ltac:(rewrite Esp; lia) Hfr2 Hbf')|].
        split; [exact HART2|]. split; [exact Hmi2|]. split; [exact Hstk2|].
        split; [congruence|]. split; [congruence|].
        split; [destruct VC as (Ev & Hc0 & _); split; [congruence| split; [exact Hc0| exact Herr2]]|].
        split; [first [exact (cr_after _ _ _ _ _ _ _ Hcrc0 Hcr2') | idtac "SK1-CR"; fail]|].
        split; [clear - Hlvc Hlv2'; lia| exact (live_keep_trans _ _ _ _ _ _ _ Hlkc Hlk2')]. }
      idtac "SK1-W2".
      pose proof (asta_pin RT Σ1 _ _ cf2 HA2e) as HA2p.
      eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf2) _
                (eq (MS (mkR (wz 0x988bc) (wz (bv_unsigned sp + -160)) gp tp u0 u1 u2 x0 (wz file) (wz 0)
                             (wz (-1)) b2 b3 b4 b5 b6 b7 (wz (file + 40)) x3 (wz 2147450880) (wz Bf) x6 x7 x8 x9 x5
                             (wz len) u3 u4 u5 u6)
                        FF2 (wz 0x988c4) fc2 None m2 (seg_rom bsegs))) cf2 mat_stable_true HA2p).
      { intros ms <-. replace (ret_pc (wz 0x988bc)) with (wz 0x988bc) by (apply bv_eq; vm_compute; reflexivity).
        rewrite gzw_wz.
        (* li a1,-1; beq a0,a1: 0 back *)
        zstep. zstep. first [if_lit | br Kr].
        apply evt_done. reflexivity. }
      intros ms' c'' <- HA3.
      exact (zw_main g len file Bf buf Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32
               j40 Henv0 Hmode Hwr HART0 Hnz Hhi Hsep Hlen Ebl Hroom Hlo Hsp Hsp0 Htop HspB HB0 HB1 HBrng Hfk Hcr Hlvr Σ1
               g1 st1 m2 (fun _ => True) (cfg_model cf2) c'' (wz 0x988bc) u0 u1 u2 x0 (wz 0) (wz (-1)) b2 b3 b4 b5 b6 b7
               x3 x5 x6 x7 x8 x9 u3 u4 u5 u6 FF2 fc2 HW2 Hfc2 ltac:(rewrite (Esz2 Hsz); exact Hsz)
               ltac:(rewrite (Esz2 Hsz); exact H8g) fdfs_only_true mat_stable_true HA3).
Qed.

(** implMA also names the model's run of its action (the [tpath] its definition carries). *)
Lemma implMA_pathA : forall {A : Type} (act : @M St A) (s0 : St) (Q : A -> St -> config -> Prop) (cf : config),
  implMA bsegs node nstep obsF act s0 Q cf ->
  implMA bsegs node nstep obsF act s0
    (fun a s' c' => (exists mo tr mo1, tpath nstep (act s0) mo tr (Ok (a, s')) mo1) /\ Q a s' c') cf.
Proof.
  intros A act s0 Q cf H Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & HQ). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho|].
  split; [exists (cfg_model cf), [], mo1; exact Hp| exact HQ].
Qed.

(** [implMA_callA] whose continuation also has the callee's model run. *)
Lemma implMA_callA_path : forall {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists mo tr mo1, tpath nstep (act s) mo tr (Ok (r, s')) mo1) /\ (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                       s10 s11 c s m lo X K O' R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) ->
     implMA bsegs node nstep obsF (k r) s' Q cf') ->
  implMA bsegs node nstep obsF (mbind act k) s Q cf.
Proof.
  intros A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf Hct He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk
         Hcr Hlv HA Hk.
  eapply implMA_bind.
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs
             | exact (implMA_pathA act s _ cf
                        (Hct ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6 F fc m c s lo Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv
                         HA))
             | exact Hk ].
Qed.

Lemma tpath_if_invA : forall {X : Type} (b : bool) (A B : @M St X) (s0 : St) mo tr r mo',
  tpath nstep ((if b then A else B) s0) mo tr r mo' -> tpath nstep (A s0) mo tr r mo' \/ tpath nstep (B s0) mo tr r mo'.
Proof. intros X b A B s0 mo tr r mo' H. destruct b; [left|right]; exact H. Qed.

Lemma tpath_gbind_invA : forall {X Y : Type} (c : @M St X) (k : X -> @M St Y) (s0 : St) mo tr (r : Y * St) mo',
  tpath nstep (gbind gops c k s0) mo tr (Ok r) mo' ->
  exists tr1 (a : X) (s1 : St) mo1 tr2, tpath nstep (c s0) mo tr1 (Ok (a, s1)) mo1 /\ tpath nstep (k a s1) mo1 tr2 (Ok r) mo'.
Proof.
  intros X Y c k s0 mo tr r mo' H. rewrite gbind_mbind in H. unfold mbind in H.
  apply ITree.tpath_ebind in H. destruct H as [[_ E]|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & _)]; [discriminate E|].
  exists tr1, a, s1, mo1, tr2. split; [exact H1| exact H2].
Qed.

Lemma tpath_gret_invA : forall {X : Type} (a : X) (s0 : St) mo tr (r : X * St) mo',
  tpath nstep (gret gops a s0) mo tr (Ok r) mo' -> r = (a, s0).
Proof.
  intros X a s0 mo tr r mo' H. rewrite gret_mret in H. unfold mret in H. cbn [tpath] in H.
  destruct H as (E & _ & _). injection E as E. symmetry. exact E.
Qed.

(** A run of gz_init that gives 0 leaves size = want (the model's [set_size (g_want _)]). *)
Lemma gz_init_want : forall (g : G) (s0 : St) mo tr (g' : G) (z : Z) (s' : St) mo1,
  tpath nstep (gz_init gops g s0) mo tr (Ok ((g', z), s')) mo1 -> z = 0 -> size_want g'.
Proof.
  intros g s0 mo tr g' z s' mo1 H Hz. unfold gz_init in H.
  destruct (g_direct g =? 0) eqn:Ed.
  all: repeat (cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H;
               apply tpath_gbind_invA in H;
               let xx := fresh "xx" in destruct H as (? & xx & ? & ? & ? & _ & H);
               lazymatch type of xx with option _ => destruct xx | sum _ _ => destruct xx | _ => idtac end).
  all: cbn [set_in g_direct] in H; rewrite ?Ed in H; cbn [set_in g_direct] in H.
  all: try (apply tpath_gret_invA in H; injection H as E1 E2 _; subst;
            first [ discriminate | lia | (unfold size_want; right; reflexivity) ]).
Qed.


Hypothesis Hinit : gz_init_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     cl_live cl_frames RT nstep fk_of cr_of lv_of phi PHI0.

Theorem gz_write_okA : gz_write_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hinit Hzero Hmemcpy Hcomp HPHI0 Hphi HKC HC Hlvi Hcri Hfkc Hfkz Hfki Hnobs AF Hkeptf Hzri Hzrd Hwr_frame Hlaws Halign client Hstk_rt Hstk_m Hstk_c Hstk_z Hstk_i Hpcm Hpcc Hpcz Hpci Hpc cstack_of cpc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "START-gz_write_okA".
  unfold gz_write_stmtA, call_contract_Ar.
  intros g file Bf len buf Hlen Ebl Hbr Hmode Hroom Hfresh Hmsgok Houtok Hsrc Hrm Hszok Hskseek.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hbf & Ha1 & Ha2 & HspB & Hwr & HB0 & HB1 & Herr0) HBs Hlo Hsp Hfc Hfd Hms HART
         Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite <- Ebl in Hcr.
  destruct Hat as [Hf Ha0]. subst a0 a1 a2.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. cbn in Hfile.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite Hfile; inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART Hin) as (_ & Hfb & _).
  assert (Hsep : file + GZ_STATE_SIZE <= lo) by lia.
  assert (Hlo160 : lo + 160 <= bv_unsigned sp) by lia.
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  assert (HroomG : gz_used g + len <= POS_MAX) by (exact (Hroom g eq_refl)).
  change (implMA bsegs node nstep obsF (gz_write gops gfuel g buf len) s
            (zw_Q Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf).
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-.
    exact (zw_pro g file Bf len buf ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
             t6 F fc m c s lo Σ ltac:(lia) Ebl Hmode Hsrc Hrm Hfresh Hmsgok Houtok Henv Hf Hbf HspB Hlo HART Hcall
             Hceil Herr0). }
  intros ms' c' [(El & m0 & j0 & j8 & j16 & j24 & j32 & j40 & j48 & -> & HW0)
                 | (Nl & m0 & j0 & j8 & j16 & j24 & j32 & j40 & x0 & -> & HW0)] HA0.
  - (* an empty write: 0 *)
    unfold gz_write. rewrite El. change (0 =? 0) with true. cbv iota. rewrite gret_mret.
    eapply (zw_ret g g 0 file Bf 0 0 buf Σ Σ); [exact HW0| lia| lia| exact Hms| exact HA0|].
    intros ms <-.
    eapply (zw_exit g g 0 file Bf 0 0 buf Σ Σ); [exact Henv0| exact Hmode| exact HW0| exact Hfc| lia
                                                | left; reflexivity| exact Hlo160| exact Hsp63| exact Hnz| exact Hhi].
  - unfold gz_write. rewrite (proj2 (Z.eqb_neq len 0) Nl). cbv iota.
    pose proof (Forall_inv HBs) as HB. cbv beta iota in HB. pose proof (HB ltac:(lia)) as HBrng.
    pose proof HW0 as (_ & _ & Hfr0 & _ & FRt0 & FRs0 & _ & _ & _ & Hrel0 & _).
    pose proof Hrel0 as Hrel0'.
    destruct Hrel0' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                        pad1 & p1 & p2 & Hhead & _).
    unfold gz_head in Hhead.
    destruct (Z.eq_dec (g_size g) 0) as [Es0|Ns0].
    + (* nothing allocated yet: gz_init, then on at 0x88e9c (or 0) *)
      rewrite (proj2 (Z.eqb_eq (g_size g) 0) Es0). rewrite gbind_mbind.
      destruct (proj1 Hfresh Es0) as (Hain0 & Hz0).
      assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
      eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
                (eq (entry_st (wz 0x98890) (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 s0 (wz file)
                       (wz file) (wz Bf) (wz len) a3 a4 a5 a6 a7 (wz (file + 40)) s3 (wz 2147450880) (wz Bf) s6 s7 s8 s9
                       s10 (wz len) t3 t4 t5 t6 F fc 0x9a0a4 m0)) c' Hms HA0).
      { intros ms <-.
        (* lw a0,0(s0); bnez a0; mv a0,s1; jal gz_init *)
        zstep. rewrite sx32_wz by lia. rewrite Es0. zstep. first [if_lit | br K1].
        zstep. zstep.
        apply evt_done. reflexivity. }
      intros ms1 c1 <- HA1.
      pose proof (Hinit g file Es0 Hmode Hain0 Hz0 Hout0 Hmsgok) as HI. unfold gz_contract_A in HI. rewrite Hpci in HI.
      pose proof HW0 as (_ & HenvA0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HART0 & _ & Hstk0 & _).
      (* gz_init's part of the budget: its credit and the fresh state's potential *)
      assert (HCW : cr_of FGz_init + C * PHI0 + (Phi g + (C + KC) * zlen buf) <= CW g (zlen buf)).
      { unfold cr_bytesa, cr_alloc, cr_bytes. rewrite (proj2 (Z.eqb_eq (g_size g) 0) Es0). cbv iota. lia. }
      assert (Hpotg : 0 <= Phi g) by (apply (gz_Phi_nonneg C KC phi HC HKC Hphi); lia).
      assert (0 <= C * PHI0) by (apply Z.mul_nonneg_nonneg; lia).
      assert (0 <= (C + KC) * zlen buf) by (apply Z.mul_nonneg_nonneg; lia).
      eapply implMA_callA_path.
      * exact HI.
      * exact HenvA0.
      * split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; rewrite Hfile in Hrel0; exact Hrel0]|].
        intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hgok| split; [exact Hnz| exact Hhi]].
      * constructor.
      * rewrite Esp. lia.
      * rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      * exact Hfc.
      * exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
      * exact (pin_mat_stable PMc (cfg_model cf) Hms).
      * exact HART0.
      * split; [rewrite Esp; exact Hstk0|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
        split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -160) with (bv_unsigned sp + (-10) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      * rewrite Esp. lia.
      * lia.
      * lia.
      * lia.
      * exact HA1.
      * intros [g0 r0] st0 cf2 [Hgpath (Σ1 & HA2 & Hfr1' & Hcr1' & Hsp01' & Hvsh1' & Hlv1' & Hlk1')].
        destruct (asta_eq RT Σ1 _ _ cf2 HA2) as (ms2 & (Hpost & Haft) & HA2e).
        destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 &
                           -> & Hfc1 & (Henv1 & _ & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hkp1 & HR1).
        destruct Haft as (HART1 & Hmi1 & Hstk1). rewrite Esp in Hstk1. cbn [ms_mem fst snd] in *.
        destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                         & Esrc0 & Edir0 & Ephi0).
        subst b0.
        replace (ret_pc (wz 0x98890)) with (wz 0x98890) by (apply bv_eq; vm_compute; reflexivity).
        pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
        assert (HW1 : WIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file Bf buf g Σ Σ1 0 g0 st0 m1
                        (ztcw j0 j8 j16 j24 j32 j40 file)).
        { split.
          { split; [exact Edir0|]. split; [lia|]. split; [unfold gz_used; rewrite Epos0, Eseek0, Eskip0; lia|].
            split; [intros Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
            split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
            split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
            split; [apply sz_keep_of; [exact Emode0| intros Hn; exfalso; apply Hn; assumption
                              | intros Hz; destruct Hr0 as [[_ H8] | [_ Hk]]; [right; exact H8| left; rewrite Hk; exact Hz]
                              | rewrite Epos0; apply Z.le_refl]|].
            split; [intros [o Eo]; exists o; rewrite Esrc0; exact Eo|].
            intros _; destruct Hr0 as [[Er0 _]|[_ Hk0]];
              [destruct Hgpath as (mo' & tr' & mo1' & Hp'); exact (gz_init_want _ _ _ _ _ _ _ _ Hp' Er0)
              | left; rewrite Hk0; exact Es0]. }
          idtac "OKA-W1".
          split; [split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
          split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr0 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr1 ltac:(rewrite Esp; lia)
                                                     (fun x _ => I)))|].
          split; [reflexivity|].
          split; [apply (rw_cells_agree bsegs m0 m1 _ _ FRt0); intros x Hx; eapply Labove; [exact Hfr1| rewrite Esp; lia
                                                                                            | exact I]|].
          split; [apply (rw_cells_agree bsegs m0 m1 _ _ FRs0); intros x Hx; eapply Labove; [exact Hfr1| rewrite Esp; lia
                                                                                            | exact I]|].
          split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
          split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
          split; [exact Houtk1|].
          split; [pose proof HW0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbf0 & _);
                  exact (ubuf_buf c s st0 m0 m1 sp _ Bf len buf HspB ltac:(lia) ltac:(rewrite Esp; lia) Hfr1 Hbf0)|].
          split; [exact HART1|]. split; [exact Hmi1|]. split; [exact Hstk1|].
          split; [exact Hfr1'|]. split; [exact Hsp01'|].
          split; [split; [exact Hvsh1'| split; [exact Hceil| first [assumption
                 | (eapply errno_frameW; [exact Hfr1|];
                    pose proof HW0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & VC0 & _);
                    exact (proj2 (proj2 VC0)))
                 | (eapply errno_frameW; [exact Hfr1|];
                    match goal with H : _ /\ _ /\ errno_cellA m0 |- _ => exact (proj2 (proj2 H)) end)
                 | idtac "OKA-ERR"; fail]]]|].
          split; [| split; [lia| exact Hlk1']].
          assert (Ephg : gz_phi phi g = 0) by (unfold gz_phi; rewrite Hz0; reflexivity).
          assert (Epot1 : Phi g0 + (C + KC) * (zlen buf - 0) = Phi g + (C + KC) * zlen buf + C * gz_phi phi g0).
          { unfold gz_Phi, gz_pot, gz_pend, gz_skp, gz_ind. rewrite Eain0, Eseek0, Eskip0, Ephg. ring. }
          rewrite Epot1. exact (cr_init C PHI0 HC _ _ _ _ _ _ _ (Z.le_refl _) Ephi0 HCW Hcr1'). }
        cbv beta iota.
        destruct Hr0 as [[-> Hsz0] | [-> Hszf]].
        -- (* gz_init gave the buffers: on at 0x88e9c *)
           change (0 =? -1) with false. cbv iota.
           eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf2) _
                     (eq (MS (mkR (wz 0x98890) (wz (bv_unsigned sp + -160)) gp tp u0 u1 u2 s0 (wz file)
                                  (wz 0) (wz (-1)) b2 b3 b4 b5 b6 b7 (wz (file + 40)) s3 (wz 2147450880) (wz Bf) s6 s7
                                  s8 s9 s10 (wz len) u3 u4 u5 u6)
                             F1 (wz 0x98898) fc1 None m1 (seg_rom bsegs))) cf2 mat_stable_true
                     (asta_pin RT Σ1 _ _ cf2 HA2e)).
           { intros ms <-. replace (ret_pc (wz 0x98890)) with (wz 0x98890) by (apply bv_eq; vm_compute; reflexivity).
             rewrite gzw_wz. zstep. zstep. first [if_lit | br Kr]. apply evt_done. reflexivity. }
           intros ms3 c3 <- HA3.
           exact (zw_seek g len file Bf buf Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24
                    j32 j40 Henv0 Hmode Hwr HART ltac:(lia) Hhi Hsep ltac:(lia) Ebl HroomG Hlo Hsp Hsp0 Htop HspB HB0 HB1
                    HBrng Hfk Hcr Hlvr Σ1 g0 st0 m1 (fun _ => True) (cfg_model cf2) c3 (wz 0x98890) u0 u1 u2 s0 (wz 0)
                    (wz (-1)) b2 b3 b4 b5 b6 b7 s3 s10 s6 s7 s8 s9 u3 u4 u5 u6 F1 fc1 HW1 Hfc1 ltac:(clear - Hsz0; lia) Hsz0
                    fdfs_only_true mat_stable_true HA3).
        -- (* gz_init failed: 0 *)
           change (-1 =? -1) with true. cbv iota. rewrite gret_mret.
           eapply (zw_ret g g0 len file Bf 0 0 buf Σ Σ1); [exact HW1| exact Ebl| lia| exact mat_stable_true
                                                         | exact (asta_pin RT Σ1 _ _ cf2 HA2e)|].
           intros ms <-. replace (ret_pc (wz 0x98890)) with (wz 0x98890) by (apply bv_eq; vm_compute; reflexivity).
           rewrite gzw_wz.
           (* li a1,-1; beq a0,a1; B: li a0,0; j 0x98c98 *)
           zstep. zstep. first [if_lit | br Kr]. zstep. zstep.
           eapply (zw_exit g g0 len file Bf 0 0 buf Σ Σ1); [exact Henv0| exact Hmode| exact HW1| exact Hfc1| lia
                                                         | left; reflexivity| exact Hlo160| exact Hsp63| exact Hnz
                                                         | exact Hhi].
    + (* the buffers allocated: on at 0x88e9c *)
      rewrite (proj2 (Z.eqb_neq (g_size g) 0) Ns0). rewrite gbind_mbind, gret_mret. apply implMA_mret_bind.
      cbv beta iota. change (0 =? -1) with false. cbv iota.
      eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
                (eq (MS (mkR ra (wz (bv_unsigned sp + -160)) gp tp t0 t1 t2 s0 (wz file) (wz (g_size g))
                             (wz Bf) (wz len) a3 a4 a5 a6 a7 (wz (file + 40)) s3 (wz 2147450880) (wz Bf) s6 s7 s8 s9 s10
                             (wz len) t3 t4 t5 t6)
                        F (wz 0x98898) fc None m0 (seg_rom bsegs))) c' Hms HA0).
      { intros ms <-.
        zstep. rewrite sx32_wz by lia. zstep. br K1.
        apply evt_done. reflexivity. }
      intros ms3 c3 <- HA3.
      exact (zw_seek g len file Bf buf Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 j32 j40
               Henv0 Hmode Hwr HART ltac:(lia) Hhi Hsep ltac:(lia) Ebl HroomG Hlo Hsp Hsp0 Htop HspB HB0 HB1 HBrng Hfk Hcr
               Hlvr Σ g s m0 PMc (cfg_model cf) c3 ra t0 t1 t2 s0 (wz (g_size g)) (wz Bf) (wz len) a3 a4 a5 a6 a7 s3 s10
               s6 s7 s8 s9 t3 t4 t5 t6 F fc HW0 Hfc Ns0 ltac:(destruct (Hszok g eq_refl Hmode) as [[E|E] _]; [exfalso; exact (Ns0 E)| exact E]) Hfd Hms HA3).
Qed.

End Gzwrite.
