(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import PGzBWTac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall GzZFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import KitBW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB GzWriteCallsB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzU Require Import UTrap.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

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
(** lwu of a word below 2^32 (GzP/GzInit's [zx32_wz]). *)
Lemma zx32_wzA : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  idtac "MARK-START zx32_wzA".
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** GzP/GzComp's [u8arr_app], at the ASan image. *)
Lemma u8arr_appA : forall m a l1 l2,
  u8arr bsegs m a (l1 ++ l2) <-> u8arr bsegs m a l1 /\ u8arr bsegs m (a + Z.of_nat (length l1)) l2.
Proof.
  idtac "MARK-START u8arr_appA".
  intros m a l1 l2. unfold u8arr. rewrite bytes_at_app, length_app, Nat2Z.inj_add. split.
  - intros [[B1 B2] (Ha & Hl & W)]. split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (a + Z.of_nat (length l1) + i) with (a + (Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros [[B1 (Ha & Hl & W1)] [B2 (Ha2 & Hl2 & W2)]]. split; [split; assumption|].
    split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_le_dec i (Z.of_nat (length l1))) as [Hlt|Hge].
    + apply W1. lia.
    + replace (a + i) with (a + Z.of_nat (length l1) + (i - Z.of_nat (length l1))) by lia. apply W2. lia.
Qed.

(** GzP/GzComp's [lput_len]. *)
Lemma lput_lenA : forall l off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

(** GzP/GzComp's [land_32]. *)
Lemma land_32A : forall v, 0 <= v < 2 ^ 32 -> Z.land v 4294967295 = v.
Proof. intros v Hv. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Section Gzzero.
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
Hypothesis Hpc : pc_of FGz_zero = 0x99320.
Hypothesis Hpci : pc_of FGz_init = 0x9a0a4.
Hypothesis Hpcc : pc_of FGz_comp = 0x9a984.
Hypothesis Hpcm : cpc_of CMemset = 0x57388.
Hypothesis Hstk_i : 144 + stack_of FGz_init <= stack_of FGz_zero.
Hypothesis Hstk_c : 144 + stack_of FGz_comp <= stack_of FGz_zero.
Hypothesis Hstk_m : 144 + cstack_of CMemset <= stack_of FGz_zero.
Hypothesis Hstk_rt : 144 + RT_STACK <= stack_of FGz_zero.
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
Hypothesis Hfki : (fk_of FGz_init <= fk_of FGz_zero)%nat.
Hypothesis Hfkc : (fk_of FGz_comp <= fk_of FGz_zero)%nat.
Hypothesis Hcri : 0 <= cr_of FGz_init.
Hypothesis Hlvi : (lv_of FGz_init <= lv_of FGz_zero)%nat.
(** The credit terms' parameters (GzAW.GzCreditA). *)
Variables (C KC : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis HC : 0 <= C.
Hypothesis HKC : 0 <= KC.
Hypothesis Hphi : forall d, 0 <= phi d.
Hypothesis HPHI0 : 0 <= PHI0.

(** The callees by their statements. *)
Hypothesis Hcomp : gz_comp_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.
Hypothesis Hmemset : memset_cspecA addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hinit : gz_init_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     cl_live cl_frames RT nstep fk_of cr_of lv_of phi PHI0.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    cl_push law 9; PGzclose_rB takes the same two). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

(** errno's cell across a call with no client writes. *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Cl Hcl_errno Hclkeep Hfkc Hfki Hlvi St client fk_of frame lv_of.
  idtac "MARK-START errno_frame".
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

(** A live chunk misses errno's cell (the image's TLS; the heap lies above or below it). *)
Lemma errno_far : forall (Σ : rts RT) (m : mem) (p n : Z), ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  TP_A - 160 <= p \/ p + n <= TP_A - 164.
Proof using AF Hfkc Hfki Hlvi RT fk_of lv_of.
  idtac "MARK-START errno_far".
  intros Σ m p n HA Hin. pose proof (af_live_range RT AF Σ m _ _ HA Hin) as (_ & _ & Hr).
  unfold SEGTOP_A, TP_A in *. lia.
Qed.

(** implMA also names the model's run of its action (the [tpath] its definition carries). *)
Lemma implMA_pathA : forall {A : Type} (act : @M St A) (s0 : St) (Q : A -> St -> config -> Prop) (cf : config),
  implMA bsegs node nstep obsF act s0 Q cf ->
  implMA bsegs node nstep obsF act s0
    (fun a s' c' => (exists mo tr mo1, tpath nstep (act s0) mo tr (Ok (a, s')) mo1) /\ Q a s' c') cf.
Proof.
  idtac "MARK-START implMA_pathA".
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
  idtac "MARK-START implMA_callA_path".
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
  idtac "MARK-START gz_init_want".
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

Local Notation Phi := (gz_Phi C KC phi).
Local Notation PhiN := (gz_PhiN C KC phi).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gz_relA := (GzRel.gz_rel bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** The walk's budget: [CZ] gz_zero's whole credit, [ci] / [li] the credit and live chunks gz_init may take, [lz]
    gz_zero's live chunks.  The credit invariant is GzCreditA's: the entry credit less [CZ], plus the work left (the
    handle's potential, and [C + K] for each zero still to come), is at most the current credit.  [gz_zero_okA] sets
    [CZ] to [cr_bytesa] at the table's gz_init entries; [gz_zero_ok2A] to [cr_bytes], where the buffers exist and
    nothing is allocated. *)
Section ZWalk.
Variables (CZ ci : Z) (li lz : nat).
Hypothesis Hcib : 0 <= ci.
Hypothesis Hlib : (li <= lz)%nat.

(** gz_zero's result, [gz_zero_stmtA]'s text, for the entry handle [g] and [len] zeros. *)
Definition zr_R (g : G) (file : Z) : G * Z -> St -> mem -> word -> Prop :=
  fun r0 s0' m0' a0' => res_w file r0 s0' m0' a0' /\ w_back g (fst r0) /\ gz_used (fst r0) <= x_pos (g_x g) + g_skip g
                        /\ (snd r0 = 0 \/ snd r0 = -1) /\ g_direct (fst r0) = g_direct g
                        /\ x_pos (g_x g) <= x_pos (g_x (fst r0))
                        /\ (snd r0 = 0 -> x_pos (g_x (fst r0)) = x_pos (g_x g) + g_skip g /\ g_skip (fst r0) = 0)
                        /\ (g_size g <> 0 -> g_size (fst r0) = g_size g)
                        /\ (snd r0 = 0 -> s_ain (g_strm (fst r0)) = 0)
                        /\ (g_size g <> 0 -> snd r0 = 0)
                        /\ s_ain (g_strm (fst r0)) = 0
                        /\ (g_size g = 0 -> g_size (fst r0) = 0 \/ 8 <= g_size (fst r0)) /\ errno_cellA m0'.

(** gz_zero's post at runtime state [Σ'] (the call's [gz_post] and [rt_after_f]). *)
Definition zr_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (g : G) (len file : Z) (r : G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 c s m lo ERRNO_IV [] (fun r0 : G * Z => owned (Some (fst r0))) (zr_R g file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** What gz_zero keeps of its entry handle [g] in the current one [gh], [d] zeros in ([zk] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v). *)
Definition zk (g gh : G) (len d : Z) : Prop :=
  g_direct gh = g_direct g /\ x_pos (g_x gh) = x_pos (g_x g) + d /\ gz_used gh <= x_pos (g_x g) + g_skip g
  /\ src_ok gh /\ room_ok gh /\ (g_size g <> 0 -> g_size gh = g_size g)
  /\ (g_size g = 0 -> g_size gh = 0 \/ 8 <= g_size gh)
  /\ (src_in g -> src_in gh) /\ (size_want g -> size_want gh)
  /\ g_skip gh = len - d /\ len = g_skip g.

Definition ZIA (sp tp : word) (sv : list cell) (c : Cl) (s : St) (m : mem) (lo file : Z) (g : G) (len : Z)
    (Σ0 Σc : rts RT) (d e : Z) (gh : G) (st : St) (mm : mem) (tcs : list cell) : Prop :=
  zk g gh len d
  /\ env_A addr env cl_live cl_frames RT Σc c st mm (owned (Some gh)) (wz (bv_unsigned sp + -144)) tp lo
  /\ frame c s st m mm sp ERRNO_IV
  /\ cells_size tcs = 40%nat /\ rw_cells bsegs mm (bv_unsigned sp + -144) tcs
  /\ rw_cells bsegs mm (bv_unsigned sp + -104) sv
  /\ file = addr (g_self gh) /\ g_fd gh = g_fd g /\ g_mode gh = GZ_WRITE
  /\ gz_relA mm file gh /\ gz_ok gh /\ fresh_ok gh /\ msg_ok gh /\ out_ok gh
  /\ ART RT Σc mm /\ mem_inv bsegs mm /\ stk bsegs mm lo (bv_unsigned sp + -144)
  /\ rt_frames RT Σc = rt_frames RT Σ0 /\ rt_sp0 RT Σc = rt_sp0 RT Σ0
  /\ (rt_vsh RT Σc = rt_vsh RT Σ0 /\ bv_unsigned sp <= rt_ceil RT Σ0)
  /\ rt_credit RT Σ0 - CZ + (PhiN gh + (C + KC) * (len - d - e)) <= rt_credit RT Σc
  /\ (length (rt_live RT Σc) <= length (rt_live RT Σ0) + li)%nat
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σc) (owned (Some g)) (owned (Some gh))
  /\ errno_cellA mm.

Definition ztc (j0 : list byte) (t8 t16 t24 : word) (file : Z) : list cell :=
  [CB 8 j0; C8 t8; C8 t16; C8 t24; C8 (wz ((file + 40) ≫ 3 + 2147450880))].

(** A round's handle: [k] bytes pending in [in] from its start, the position [k] further. *)
Definition zround (gh : G) (k : Z) : G := set_src (SrcIn 0) (set_ain k gh).

(** A round's count: at most [size], at most what is left. *)
Definition zk_n (gh : G) (left : Z) : Z := if g_size gh >? left then left else g_size gh.

(** A round's handle is [gz_ok] ([zr_ok_round] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v). *)
Lemma zr_ok_roundA : forall (g : G) k, gz_ok g -> 0 <= k < 2 ^ 32 ->
  gz_ok (zround g k).
Proof using Hclkeep Hcl_errno. intros g k H Hk. unfold zround, gz_ok in *. destruct g; cbn in *. unfold in_int in *. first [ decompose [and] H; repeat (first [assumption | split]); lia | intuition lia ]. Qed.

(** A round of [k] zeros (at least 1) moves them from the zeros to come into the pending input: the work left
    (GzCreditA's potential, and [C + K] for each zero to come) does not grow, and the gz_comp after the round is
    prepaid. *)
Lemma zr_W_roundA : forall (gh : G) k R, 1 <= k -> s_ain (g_strm gh) = 0 ->
  PhiN (zround gh k) + (C + KC) * (R - k) <= PhiN gh + (C + KC) * R.
Proof using Hlib lz li HKC HC Hlvi Hfkc Hfki lv_of fk_of Hclkeep Hcl_errno.
  idtac "MARK-START zr_W_roundA".
  intros gh k R Hk Hs.
  assert (E1 : s_ain (g_strm (zround gh k)) = k) by reflexivity.
  assert (E2 : gz_phi phi (zround gh k) = gz_phi phi gh) by reflexivity.
  unfold gz_PhiN, gz_ind. rewrite E1, E2, Hs. rewrite (proj2 (Z.eqb_neq k 0) ltac:(lia)). cbn [Z.eqb].
  nia.
Qed.
(** The saved registers' cells. *)
Definition zsv (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** The epilogue at 0x8993c (the result from a1; ra, s0..s11 back; the frame popped; the return). *)
Lemma zr_exit : forall (g gh : G) (len file d r : Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m mm : mem) (lo : Z)
    (tcs : list cell)
    (r0 t0 t1 t2 x0 x1 a0 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE ->
  ZIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file g len Σ0 Σc d 0 gh st mm tcs ->
  frm0 fc -> 0 <= d <= len -> (r = 0 \/ r = -1) -> (r = 0 -> d = len) -> s_ain (g_strm gh) = 0 ->
  (g_size g <> 0 -> r = 0) ->
  lo + 144 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 ->
  evt bsegs (zr_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file (gh, r) st)
    (MS (mkR r0 (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 x1 x0 a0 (wz r) a2 a3 a4 a5 a6 a7 x2 x3 x4 x7 x6 x5 x8
             x10 x9 x11 t3 t4 t5 t6)
        F (wz 0x9961c) fc None mm (seg_rom bsegs)).
Proof using Hlib lz Hlvi Hfkc Hfki lv_of fk_of Hlaws client Hclkeep Hcl_errno.
  idtac "MARK-START zr_exit".
  intros g gh len file d r Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm lo tcs r0 t0 t1 t2 x0
         x1 a0 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc Henv0 Hmode
         (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh'
          & Hmsg' & Houtk' & HART & Hmi & Hstk & _ & _ & _ & _ & _ & _ & Herrno)
         Hfc Hd Hr Hr0 Hra Hrz Hlo Hsp63 Hnz Hhi.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & Lpop & _).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Hs144 : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FRt) as Hst1. rewrite Htcs in Hst1. change (Z.of_nat 40) with 40 in Hst1.
  replace (bv_unsigned sp + -144 + 40) with (bv_unsigned sp + -104) in Hst1 by lia.
  pose proof (stk_of_rw_cells bsegs _ _ _ FRs) as Hst2. unfold zsv in Hst2.
  cbn [cells_size csize Nat.add Z.of_nat] in Hst2. change (Z.of_nat 104) with 104 in Hst2.
  replace (bv_unsigned sp + -104 + 104) with (bv_unsigned sp) in Hst2 by lia.
  pose proof (stk_merge bsegs mm _ _ _ Hst1 Hst2 ltac:(lia)) as Hsfr. clear Hst1 Hst2 FRt.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  unfold zsv in FRs.
  do 16 zstep.
  unfold keep in Ksfr, Kenv, KART, Kstk, Krel.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st mm _ sp _ tp lo s m _ Kenv Henv0); [rewrite Hs144; lia| rewrite Hs144; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact Hfr'|]. split; [apply keeps_nil|].
    destruct Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
    unfold zr_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]| split; [exact Hfresh'| split; [exact Hmsg'| exact Houtk']]].
      split.
      - split; [exact Efile| exact Krel].
      - intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hok'| split; [lia| unfold GZ_STATE_SIZE in *; lia]]. }
    split; [unfold w_back; split; [rewrite Emode', Hmode; reflexivity| split; [exact Efd| split; [intros _ _; split; [exact Hsr| exact Hrr]| split; [exact Esrc| exact Ewant]]]]|].
    split; [exact Eu|]. split; [exact Hr|]. split; [exact Edir|]. split; [lia|].
    split; [intros E; specialize (Hr0 E); split; lia|]. split; [exact Esk|]. split; [intros _; exact Hra|].
    split; [exact Hrz| split; [exact Hra| split; [exact Esk0| exact Herrno]]].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs mm lo (bv_unsigned sp + -144) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** A call that keeps the position and the handle's [gz_used] keeps [skip] (gz_ok's seek law). *)
Lemma gz_skip_same : forall g g' : G, gz_ok g -> gz_ok g' -> x_pos (g_x g') = x_pos (g_x g) ->
  gz_used g' = gz_used g -> g_skip g' = g_skip g.
Proof using Cl DS Hcl_errno Hclkeep Hfkc Hfki Hlib Hlvi IS St client fk_of frame li lv_of lz ptr.
  idtac "MARK-START gz_skip_same".
  intros g g' H H' Hp Hu. unfold gz_used in Hu. rewrite Hp in Hu.
  rewrite (gz_ok_seek g H), (gz_ok_seek g' H') in Hu.
  destruct (g_skip g =? 0) eqn:Eg; destruct (g_skip g' =? 0) eqn:Eg'; rewrite ?Eg, ?Eg' in Hu; try (cbn in Hu);
  first [apply Z.eqb_eq in Eg | apply Z.eqb_neq in Eg]; first [apply Z.eqb_eq in Eg' | apply Z.eqb_neq in Eg']; lia.
Qed.

(** The stack lies above errno's cell. *)
Lemma errno_above : forall (Σ : rts RT) (m : mem) (x : Z), ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= x ->
  outside ERRNO_IV x.
Proof using AF Hfkc Hfki Hlib Hlvi RT fk_of li lv_of lz.
  idtac "MARK-START errno_above".
  intros Σ m x HA Hx. pose proof (af_sp0_range RT AF Σ m HA) as Hr.
  unfold ERRNO_IV, TP_A, SEGTOP_A in *. cbn [outside]. split; [lia| exact I].
Qed.

(** A signed byte 0 (an [lb] of a zero shadow byte) is the zero word. *)
Lemma sxb0A : sxb (Z_to_bv 8 0) = Z_to_bv 64 0.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** A loop round, from the loop head at 0x898a4 ([len - d] zeros left) to gz_comp's entry: n = min(left, size)
    (both arms meet at 0x898c0), then avail_in = n, next_in = in, x.pos + n, each access behind its check. *)
Lemma zr_round : forall (g gh : G) (len file d : Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm : mem) (lo : Z) (j0 : list byte) (t8 t16 t24 : word)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ZIA sp tp sv c s m lo file g len Σ0 Σc d 0 gh st mm (ztc j0 t8 t16 t24 file) ->
  g_size gh <> 0 -> s_ain (g_strm gh) = 0 -> 0 <= d < len -> len < 2 ^ 63 -> x_pos (g_x g) + len <= POS_MAX -> 0 < file ->
  file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> lo + 144 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs
    (fun ms => exists mm2 : mem,
       ms = entry_st (wz 0x99550) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) (wz file)
              (wz 0) a2 a3 a4 a5 a6 a7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880))
              (wz (file + 16)) (wz (zk_n gh (len - d))) (wz ((file + 144) ≫ 3 + 2147450880))
              (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
              (wz ((file + 136) ≫ 3 + 2147450880)) t3 t4 t5 t6 F fc 0x9a984 mm2
       /\ ZIA sp tp sv c s m lo file g len Σ0 Σc d (zk_n gh (len - d)) (zround gh (zk_n gh (len - d))) st mm2
            (ztc j0 t8 t16 t24 file))
    (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880)) (wz (file + 16))
             s5v (wz ((file + 144) ≫ 3 + 2147450880))
             (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
             (wz ((file + 136) ≫ 3 + 2147450880)) t3 t4 t5 t6)
        F (wz 0x994fc) fc None mm (seg_rom bsegs)).
Proof using Hlib lz HKC HC Hlvi Hfkc Hfki lv_of fk_of AF Hzri Hzrd Hlaws client Hclkeep Hcl_errno.
  idtac "MARK-START zr_round".
  intros g gh len file d Σ0 Σc sp gp tp sv c s st m mm lo j0 t8 t16 t24 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5v t3
         t4 t5 t6 F fc HZ Hsz Hain0 Hd Hlen Hpm Hnz Hhi Hsep Hlo Hsp63.
  pose proof HZ as (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  unfold ztc in FRt.
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)).
  { rewrite Efile. inversion Hlive; assumption. }
  assert (Hk : 0 < zk_n gh (len - d) <= len - d /\ zk_n gh (len - d) <= g_size gh).
  { unfold zk_n. destruct (Z.gtb_spec (g_size gh) (len - d)); lia. }
  set (k := zk_n gh (len - d)) in *.
  assert (Hb16 : 0 <= (file + 16) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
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
  (* the shadow bytes of size and avail_in, at the loop head *)
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 40) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 40) 8 ltac:(lia)); lia) ltac:(lia)) as SH40.
  pose proof (acc_zero_byte mm _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  pose proof (acc_zero_byte mm _ _ (file + 112) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH112.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH40 ltac:(cbn; lia)) as RD40.
  rewrite Z.add_0_r in RD40. cbn [firstn skipn] in RD40.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH112 ltac:(cbn; lia)) as RD112.
  rewrite Z.add_0_r in RD112. cbn [firstn skipn] in RD112.
  clear SH40 SH136 SH112.
  pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
  pose proof (keep_intro _ Hfr') as Kfr. clear Hfr'.
  pose proof Hfields as (_ & _ & _ & _ & _ & Eskm & _).
  assert (Eskl : skip = len - d) by lia.
  pose proof (keep_intro _ Hfields) as Kfields. clear Hfields.
  pose proof (keep_intro _ Hmem) as Kmem. clear Hmem.
  pose proof (keep_intro _ Hz) as Kz. clear Hz.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl bsegs mm) as WMs.
  (* lbu a0,0(s9); bnez a0 (the left count's shadow: s1+112) *)
  zstep. zstep. first [if_lit | br K1].
  (* ld a0,32(sp); lb a0,0(a0); ld s5,0(s4); bnez a0 *)
  zstep. zstep. zstep.
  rewrite sxb0A.
  replace (bv_eqb (wz 0) (wz 0)) with true by (vm_compute; reflexivity).
  cbn [negb andb].
  first [if_lit | br K1 | zstep].
  replace (bv_eqb (wz 0) (wz 0)) with true by (vm_compute; reflexivity).
  cbn [negb].
  (* lwu a0,0(s0); blt s5,a0 *)
  zstep. rewrite zx32_wzA by lia. zstep.
  match goal with |- evt _ ?P _ => set (PR := P) end.
  (* both arms of [n = min(skip, size)] meet at 0x89ddc with n in s5 and size in a0 *)
  assert (RND : forall s5w, s5w = wz k ->
     evt bsegs PR
       (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) (wz (g_size gh)) a1 a2 a3
                a4 a5 a6 a7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880)) (wz (file + 16))
                s5w (wz ((file + 144) ≫ 3 + 2147450880))
                (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
                (wz ((file + 136) ≫ 3 + 2147450880)) t3 t4 t5 t6)
           F (wz 0x99520) fc None mm (seg_rom bsegs))).
  { intros s5w ->. subst PR.
    unfold keep in Kfields.
    pose proof Kfields as Hfields0.
    destruct Kfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    destruct (F1 Hsz) as (pin & Epin & Einp).
    assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
    assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
    { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
      cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
      rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
    unfold keep in Kmem.
    pose proof Kmem as Hm. destruct Hm as (Hinb & _). specialize (Hinb Hsz).
    pose proof (keep_intro _ Hinb) as KHin. clear Hinb.
    assert (Hsep' : file + 248 <= bv_unsigned sp + -144) by (unfold GZ_STATE_SIZE in Hsep; lia).
    (* lb a0,0(s8); bnez a0: avail_in's check *)
    zstep. zstep. first [if_lit | br K2].
    (* sw s5,0(s2): avail_in = n *)
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m1 end.
    unfold keep in KART.
    pose proof (art_live_store RT AF Σc mm m1 file GZ_STATE_SIZE file (file + 184) KART Hin ltac:(lia)
                  ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART1.
    pose proof (keep_intro _ KART) as KART0. clear KART.
    pose proof (af_acc_live RT AF Σc m1 _ _ HART1 Hin) as (_ & Hacc1). unfold GZ_STATE_SIZE in Hacc1.
    pose proof (acc_zero_byte m1 _ _ (file + 48) Hacc1 ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (file + 48) 8 ltac:(lia)); lia) ltac:(lia)) as SH48.
    pose proof (acc_zero_byte m1 _ _ (file + 136) Hacc1 ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (file + 136) 8 ltac:(lia)); lia) ltac:(lia)) as SH128.
    clear Hacc1 HART1.
    pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH48 ltac:(cbn; lia)) as RD48.
    rewrite Z.add_0_r in RD48. cbn [firstn skipn] in RD48.
    pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH128 ltac:(cbn; lia)) as RD128.
    rewrite Z.add_0_r in RD128. cbn [firstn skipn] in RD128.
    clear SH48 SH128.
    (* lbu a0,0(s10); bnez; lbu a0,0(s11); bnez: in's and next_in's checks *)
    zstep. zstep. first [if_lit | br K3].
    zstep. zstep. first [if_lit | br K4].
    (* ld a0,0(s3); sd a0,136(s1): next_in = in *)
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
    (* mv a0,s1; li a1,0; jal gz_comp *)
    zstep. zstep. zstep.
    unfold keep in KART0, KHin, Kenv, Kfr, Kz, Krel.
    set (g2 := zround gh k).
    assert (Hin2 : u8arr bsegs m2 inp (gz_bytes (b_data (g_in gh)))).
    { eapply u8arr_transport; [exact KHin| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl. lia. }
    assert (Hrel2 : gz_relA m2 file g2).
    { rewrite Efile.
      eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
               mm m2 gh g2 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
               nxt start skip no how eof past rst ao).
      - exact Hsz.
      - exact Hfields0.
      - exact Kmem.
      - rewrite <- Efile. exact Kz.
      - exact Hdisj.
      - exact Hrng.
      - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
        eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
        rewrite <- Efile in Hx. split; [lia| exact I].
      - rewrite <- Efile. exact Hhead.
      - rewrite <- Efile. exact Hzs.
      - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
        { intros _. cbn. lia. }
        { intros _. split; [intros _; cbn; left; split; [lia| split; [lia| rewrite Hdl; lia]]
                           | intros E; exfalso; exact (Hsz E)]. }
      - exact Hin2.
      - intros _. exists 0. split; [reflexivity|]. split; [lia|]. cbn. rewrite Hdl. lia.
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
    pose proof (art_live_store RT AF Σc mm m2 file GZ_STATE_SIZE file (file + 184) KART0 Hin ltac:(lia)
                  ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART3.
    assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some gh))))
      by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
    destruct (Lown c st mm m2 _ (wz (bv_unsigned sp + -144)) tp lo Kenv) as [Henv2 Hf2].
    { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
      pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
    { exact WMs. }
    { assumption. }
    assert (Esp : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
    assert (Herr2 : errno_cellA m2).
    { refine (errno_munch mm m2 _ Herrno MUs WMs _).
      cbn [disjoint_from]. split; [| exact I].
      pose proof (errno_far Σc mm file GZ_STATE_SIZE KART0 Hin) as Hfar. unfold GZ_STATE_SIZE in *. lia. }
    apply evt_done. exists m2. split; [reflexivity|].
    split.
    { split; [exact Edir|]. split; [exact Ep|]. split; [exact Eu|].
      split; [intros _; exists 0; reflexivity|].
      split; [intros _ _; cbn; unfold in_off; cbn; lia|]. split; [exact Esk|]. split; [exact Esk0|].
      split; [intros _; exists 0; reflexivity|]. split; [intros H; exact (Ewant H)|]. split; [exact Eskp| exact Elen]. }
    split; [split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf2 ltac:(rewrite Esp; lia) (fun x H => I)))|].
    split; [exact Htcs|]. split; [exact FRt|]. split; [exact FRs|].
    split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
    split; [exact Hrel2|].
    split; [apply zr_ok_roundA; [exact Hok'| lia]|].
    split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')]|].
    split; [exact Hmsg'|]. split; [exact Houtk'|].
    split; [exact HART3|]. split; [assumption|]. split; [exact Hstk|].
    split; [exact Efr|]. split; [exact Esp0|]. split; [exact VC|].
    split; [| split; [exact Hlvc| split; [exact Hlkc| exact Herr2]]].
    (* the round moves its [k] zeros from the zeros to come into the pending input *)
    assert (Hcr2 : rt_credit RT Σ0 - CZ + (PhiN g2 + (C + KC) * (len - d - k)) <= rt_credit RT Σc).
    { pose proof (zr_W_roundA gh k (len - d) ltac:(lia) Hain0) as HW.
      unfold g2. clear - Hcrc HW; nia. }
    exact Hcr2. }
  brf Kb.
  - apply RND. unfold k, zk_n. try rewrite !signed_wz in Kb by lia. try rewrite Eskl.
    destruct (Z.gtb_spec (g_size gh) (len - d)); [reflexivity| lia].
  - zstep. apply RND. unfold k, zk_n. try rewrite !signed_wz in Kb by lia. try rewrite Eskl.
    destruct (Z.gtb_spec (g_size gh) (len - d)); [lia| reflexivity].
Qed.

(** A gz_comp(state, Z_NO_FLUSH) call from the body (return address [rpc]), back with the handle carried: the
    continuation [Hk] from the return state. *)
Lemma zr_callcE : forall (g gh : G) (file len d e : Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm : mem) (lo : Z) (tcs : list cell) (rpc : Z) (K : G * Z -> M St (G * Z))
    (Q : G * Z -> St -> config -> Prop) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (t0 t1 t2 x0 x1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  ZIA sp tp sv c s m lo file g len Σ0 Σc d e gh st mm tcs -> 0 <= len - d - e ->
  frm0 fc -> 0 < s_ain (g_strm gh) < 2 ^ 31 -> g_size gh <> 0 -> wr_ok s (g_fd g) -> 0 < file ->
  file + GZ_STATE_SIZE < 2 ^ 63 -> lo <= bv_unsigned sp - stack_of FGz_zero -> bv_unsigned sp mod 16 = 0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP ->
  (length (rt_frames RT Σ0) + fk_of FGz_zero <= FRAMES_MAX)%nat -> CZ <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat lz <= LIVE_MAX ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (entry_st (wz rpc) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 x1 x0 (wz file) (wz 0) a2 a3 a4 a5 a6 a7 x2 x3
                  x4 x7 x6 x5 x8 x10 x9 x11 t3 t4 t5 t6 F fc 0x9a984 mm)) cf ->
  (forall (Σ3 : rts RT) (g3 : G) (r : Z) (st1 : St) (m1 : mem) (cf3 : config)
          (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F3 : bvmap 5 word) (fc3 : bv 32),
     ZIA sp tp sv c s m lo file g len Σ0 Σ3 d e g3 st1 m1 tcs -> frm0 fc3 -> (r = 0 \/ r = -1) ->
     (g_size gh <> 0 -> g_size g3 = g_size gh) -> (g_size gh <> 0 -> r = 0) -> s_ain (g_strm g3) = 0 ->
     ASTA RT Σ3 (fun _ => True)
       (eq (MS (mkR (wz rpc) (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 x1 x0 (gzw r) b1 b2 b3 b4 b5 b6 b7 x2 x3 x4
                    x7 x6 x5 x8 x10 x9 x11 u3 u4 u5 u6)
               F3 (ret_pc (wz rpc)) fc3 None m1 (seg_rom bsegs))) cf3 ->
     implMA bsegs node nstep obsF (K (g3, r)) st1 Q cf3) ->
  implMA bsegs node nstep obsF (mbind (gz_comp gops gfuel gh Z_NO_FLUSH) K) st Q cf.
Proof using Hlib Hcomp HKC HC Hlvi Hfkc Hfki lv_of Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_c Hpcc pc_of Hclkeep Hcl_errno.
  idtac "MARK-START zr_callcE".
  intros g gh file len d e Σ0 Σc sp gp tp sv c s st m mm lo tcs rpc K Q PMc mo0 cf t0 t1 t2 x0 x1 a2 a3 a4 a5 a6 a7 x2 x3
         x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc HZ Hde Hfc Hain Hsz Hwr Hnz Hhi Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr Hfd HM HA
         Hk.
  destruct HZ as (Hzk & Henv' & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh' & Hmsg' & Houtk'
                  & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  unfold RT_STACK in Hstk_rt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -144)) = bv_unsigned sp + -144)
    by (apply unsigned_lit; unfold USTACK_TOP in Htop; lia).
  pose proof (Hcomp gh file Z_NO_FLUSH 0) as HCo. rewrite Hpcc in HCo.
  (* the pending input's gz_comp is prepaid *)
  assert (HcN : cr_compN C KC phi gh = PhiN gh).
  { unfold cr_compN, gz_PhiN, gz_ind. rewrite (proj2 (Z.eqb_neq (s_ain (g_strm gh)) 0) ltac:(lia)). ring. }
  assert (Hcrc0 : rt_credit RT Σ0 - CZ + (cr_compN C KC phi gh + (C + KC) * (len - d - e))
                    <= rt_credit RT Σc) by (rewrite HcN; exact Hcrc).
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
    + intros bs off ua Esrs Ha. destruct (Hsr Ha) as [o Eo]. rewrite Eo in Esrs. discriminate Esrs.
    + split; [| exact Herrno].
      intros bs off Esrs Ha. destruct (Hsr Ha) as [o Eo]. rewrite Eo in Esrs. discriminate Esrs.
  - (* the pending input is in the state's own buffer: no caller buffer *)
    cbv beta. destruct (s_src (g_strm gh)) as [off|bs off] eqn:Es; [constructor|].
    constructor; [| constructor]. intros Hn. exfalso.
    destruct (Hsr ltac:(lia)) as [off' Eo]. rewrite Eo in Es. discriminate.
  - rewrite Esp. lia.
  - rewrite Esp. replace (bv_unsigned sp + -144) with (bv_unsigned sp + (-9) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - exact Hfc.
  - exact (pin_fdfs_only PMc mo0 Hfd).
  - exact (pin_mat_stable PMc mo0 HM).
  - exact HART.
  - split; [rewrite Esp; exact Hstk|]. split; [rewrite Esp0; exact Hsp0|].
    split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia|].
    rewrite Esp. replace (bv_unsigned sp + -144) with (bv_unsigned sp + (-9) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp.
  - destruct VC as [Ev Hc0]. rewrite Esp, (rt_ceil_vsh RT Σ0 Σc Ev). lia.
  - rewrite Efr. lia.
  - assert (Hnn : 0 <= (C + KC) * (len - d - e)) by (apply Z.mul_nonneg_nonneg; lia). lia.
  - lia.
  - exact HA.
  - intros [g3 r] st1 cf3 (Σ3 & HA2 & Hfr3' & Hcr3' & Hsp03' & Hvsh3' & Hlv3' & Hlk3').
    cbv beta in Hcr3'. unfold cr_backN in Hcr3'. cbn [fst] in Hcr3'.
    destruct (asta_eq RT Σ3 _ _ cf3 HA2) as (ms3 & (Hpost & Haft) & HA3).
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & m1 &
                       -> & Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
    destruct Haft as (HART3 & Hmi3 & Hstk3). rewrite Esp in Hstk3. cbn [ms_mem fst snd] in *.
    destruct HR3 as (((Ea0 & Hgzf3) & Hfresh3 & Hmsg3 & Hout3) & Hwb & Eu3 & Hr & Esz & Ep3 & Hain3 & Edir3 & Hnf3
                     & Hain0 & Herr3).
    subst b0.
    pose proof Hgzf3 as [[Hfile3 Hrel3] Hok3]. destruct (Hok3 g3 eq_refl) as [Hgok3 _].
    destruct Hwb as (Emd3 & Efd3 & Hsr3 & Hsi3 & Hwa3).
    apply (Hk Σ3 g3 r st1 m1 cf3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc3); [| exact Hfc3 | exact Hr | exact Esz
                                                                                  | exact Hnf3 | exact Hain0 | exact HA3].
    split.
    { split; [rewrite Edir3; exact Edir|]. split; [rewrite Ep3; exact Ep|]. split; [rewrite Eu3; exact Eu|].
      destruct (Hsr3 Hsr Hrr) as [Hsra Hrra]. split; [exact Hsra|]. split; [exact Hrra|].
      split; [intros Hs0; rewrite <- (Esk Hs0); apply Esz; rewrite (Esk Hs0); exact Hs0|].
      split; [intros Hz0; destruct (Esk0 Hz0) as [E0|E8]; [exfalso; match goal with H : g_size gh <> 0 |- _ => exact (H E0) end| right; rewrite (Esz ltac:(lia)); exact E8]|].
      split; [intros H; exact (Hsi3 (Esrc H))|]. split; [intros H; exact (Hwa3 (Ewant H))|].
      split; [rewrite (gz_skip_same gh g3 Hok' Hgok3 Ep3 Eu3); exact Eskp| exact Elen]. }
    split; [exact Henv3|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr3 ltac:(rewrite Esp; lia) (fun x H => H)))|].
    split; [exact Htcs|].
    split; [apply (rw_cells_agree bsegs mm m1 _ _ FRt); intros x Hx; eapply Labove; [exact Hfr3| rewrite Esp; lia| eapply (errno_above Σc mm _ HART); rewrite Esp in *; lia]|].
    split; [apply (rw_cells_agree bsegs mm m1 _ _ FRs); intros x Hx; eapply Labove; [exact Hfr3| rewrite Esp; lia| eapply (errno_above Σc mm _ HART); rewrite Esp in *; lia]|].
    split; [exact Hfile3|]. split; [rewrite Efd3; exact Efd|]. split; [rewrite Emd3; exact Emode'|].
    split; [exact Hrel3|]. split; [exact Hgok3|]. split; [exact Hfresh3|]. split; [exact Hmsg3|]. split; [exact Hout3|].
    split; [exact HART3|]. split; [exact Hmi3|]. split; [exact Hstk3|].
    split; [congruence|]. split; [congruence|].
    split; [destruct VC as [Ev Hc0]; split; [congruence| exact Hc0]|].
    split; [rewrite HcN in Hcr3'; lia|].
    split; [lia| split; [exact (live_keep_trans _ _ _ _ _ _ _ Hlkc Hlk3')| exact Herr3]].
Qed.

Lemma zr_callc : forall (g gh : G) (file len d : Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm : mem) (lo : Z) (tcs : list cell) (rpc : Z) (K : G * Z -> M St (G * Z))
    (Q : G * Z -> St -> config -> Prop) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (t0 t1 t2 x0 x1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  ZIA sp tp sv c s m lo file g len Σ0 Σc d (s_ain (g_strm gh)) gh st mm tcs -> d <= len ->
  s_ain (g_strm gh) <= len - d ->
  frm0 fc -> 0 < s_ain (g_strm gh) < 2 ^ 31 -> g_size gh <> 0 -> wr_ok s (g_fd g) -> 0 < file ->
  file + GZ_STATE_SIZE < 2 ^ 63 -> lo <= bv_unsigned sp - stack_of FGz_zero -> bv_unsigned sp mod 16 = 0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP ->
  (length (rt_frames RT Σ0) + fk_of FGz_zero <= FRAMES_MAX)%nat -> CZ <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat lz <= LIVE_MAX ->
  fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (entry_st (wz rpc) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 x1 x0 (wz file) (wz 0) a2 a3 a4 a5 a6 a7 x2 x3
                  x4 x7 x6 x5 x8 x10 x9 x11 t3 t4 t5 t6 F fc 0x9a984 mm)) cf ->
  (forall (Σ3 : rts RT) (g3 : G) (r : Z) (st1 : St) (m1 : mem) (cf3 : config)
          (u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F3 : bvmap 5 word) (fc3 : bv 32),
     ZIA sp tp sv c s m lo file g len Σ0 Σ3 d (s_ain (g_strm gh)) g3 st1 m1 tcs -> frm0 fc3 -> (r = 0 \/ r = -1) ->
     (g_size gh <> 0 -> g_size g3 = g_size gh) -> (g_size gh <> 0 -> r = 0) -> s_ain (g_strm g3) = 0 ->
     ASTA RT Σ3 (fun _ => True)
       (eq (MS (mkR (wz rpc) (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 x1 x0 (gzw r) b1 b2 b3 b4 b5 b6 b7 x2 x3 x4
                    x7 x6 x5 x8 x10 x9 x11 u3 u4 u5 u6)
               F3 (ret_pc (wz rpc)) fc3 None m1 (seg_rom bsegs))) cf3 ->
     implMA bsegs node nstep obsF (K (g3, r)) st1 Q cf3) ->
  implMA bsegs node nstep obsF (mbind (gz_comp gops gfuel gh Z_NO_FLUSH) K) st Q cf.
Proof using Hlib Hcomp HKC HC Hlvi Hfkc Hfki lv_of Hnobs AF Hwr_frame Hlaws client Hstk_rt Hstk_c Hpcc pc_of Hclkeep Hcl_errno.
  intros g gh file len d Σ0 Σc sp gp tp sv c s st m mm lo tcs rpc K Q PMc mo0 cf t0 t1 t2 x0 x1 a2 a3 a4 a5 a6 a7 x2 x3
         x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc HZ Hdl Hle.
  apply (zr_callcE g gh file len d (s_ain (g_strm gh)) Σ0 Σc sp gp tp sv c s st m mm lo tcs rpc K Q PMc mo0 cf t0 t1 t2
           x0 x1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 F fc HZ ltac:(lia)).
Qed.

Definition ztc0 (j0 j8 j16 j24 : list byte) (file : Z) : list cell :=
  [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24; C8 (wz ((file + 40) ≫ 3 + 2147450880))].

(** The first round, from 0x897d0 (nothing pending, [len] not 0) to memset's entry: n = min(len, size) (both arms
    meet at 0x897f4), then memset(in, 0, n). *)
Lemma zr_f1 : forall (g gh : G) (len file : Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm : mem) (lo : Z) (j0 j8 j16 j24 : list byte)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x5 x6 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ZIA sp tp sv c s m lo file g len Σ0 Σc 0 0 gh st mm (ztc0 j0 j8 j16 j24 file) ->
  g_size gh <> 0 -> 0 < len < 2 ^ 63 -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 ->
  file + GZ_STATE_SIZE <= lo -> lo + 144 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs
    (fun ms => exists q : ptr, b_ptr (g_in gh) = Some q /\
       ms = entry_st (wz 0x99428) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40))
              (wz (addr q)) (wz 0) (wz (zk_n gh len)) a3 a4 a5 a6 a7 (wz (file + 144)) (wz (file + 48))
              (wz (file + 112)) (wz 2147450880) x6 (wz (zk_n gh len)) (wz ((file + 144) ≫ 3 + 2147450880))
              (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880)) x11 t3 t4 t5 t6 F fc 0x57388 mm)
    (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (file + 144)) x3 x4 (wz 2147450880) x6 x5 (wz ((file + 144) ≫ 3 + 2147450880)) x10 x9 x11
             t3 t4 t5 t6)
        F (wz 0x993d0) fc None mm (seg_rom bsegs)).
Proof using Hlib lz Hlvi Hfkc Hfki lv_of fk_of AF Hclkeep Hcl_errno.
  idtac "MARK-START zr_f1".
  intros g gh len file Σ0 Σc sp gp tp sv c s st m mm lo j0 j8 j16 j24 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x5 x6
         x9 x10 x11 t3 t4 t5 t6 F fc HZ Hsz Hlen Hnz Hhi Hsep Hlo Hsp63.
  pose proof HZ as (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  unfold ztc0 in FRt.
  pose proof Hfields as (_ & _ & _ & _ & _ & Eskm & _).
  assert (Eskl : skip = len) by lia.
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)).
  { rewrite Efile. inversion Hlive; assumption. }
  assert (Hk : 0 < zk_n gh len <= len /\ zk_n gh len <= g_size gh).
  { unfold zk_n. destruct (Z.gtb_spec (g_size gh) len); lia. }
  set (k := zk_n gh len) in *.
  assert (Hb40 : 0 <= (file + 40) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb48 : 0 <= (file + 48) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb112 : 0 <= (file + 112) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 40) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 40) 8 ltac:(lia)); lia) ltac:(lia)) as SH40.
  pose proof (acc_zero_byte mm _ _ (file + 48) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 48) 8 ltac:(lia)); lia) ltac:(lia)) as SH48.
  pose proof (acc_zero_byte mm _ _ (file + 112) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH112.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH40 ltac:(cbn; lia)) as RD40.
  rewrite Z.add_0_r in RD40. cbn [firstn skipn] in RD40.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH48 ltac:(cbn; lia)) as RD48.
  rewrite Z.add_0_r in RD48. cbn [firstn skipn] in RD48.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH112 ltac:(cbn; lia)) as RD112.
  rewrite Z.add_0_r in RD112. cbn [firstn skipn] in RD112.
  clear SH40 SH48 SH112.
  (* B: add s3,s0,48; srl s9,s3,3; add s9,s9,s5; lbu a0,0(s9); bnez a0 (in's shadow first; A checked it last) *)
  zstep. zstep. try rewrite (Z.mod_small (file + 48) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep. zstep. first [if_lit | br K2].
  (* B: ld a0,32(sp); lb a1,0(a0); ld a0,0(s3); bnez a1 (in loaded before the size checks) *)
  zstep. zstep. zstep. zstep. first [if_lit | br K1].
  (* B: add s4,s0,112; srl s10,s4,3; add s10,s10,s5; lbu a1,0(s10); bnez a1 *)
  zstep. zstep. try rewrite (Z.mod_small (file + 112) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep. zstep. first [if_lit | br K0].
  (* B: lwu a1,0(s1); ld s7,0(s4); blt s7,a1 *)
  zstep. rewrite zx32_wzA by lia. zstep. zstep.
  match goal with |- evt _ ?P _ => set (PR := P) end.
  assert (RND : forall s5w, s5w = wz k ->
     evt bsegs PR
       (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) (wz inp) (wz (g_size gh))
                a2 a3 a4 a5 a6 a7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz 2147450880) x6 s5w
                (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 48) ≫ 3 + 2147450880))
                (wz ((file + 112) ≫ 3 + 2147450880)) x11 t3 t4 t5 t6)
           F (wz 0x99418) fc None mm (seg_rom bsegs))).
  { intros s5w ->. subst PR.
    (* B: sll a2,s7,32; srl a2,a2,32; li a1,0; jal memset *)
    zstep. zstep. rewrite (Z.mod_small k 4294967296) by lia.
    zstep. zstep.
    destruct Hfields as (F1 & _). destruct (F1 Hsz) as (pin & Epin & Einp).
    apply evt_done. exists pin. split; [exact Epin|]. rewrite <- Einp. reflexivity. }
  brf Kb.
  - apply RND. unfold k, zk_n. try rewrite !signed_wz in Kb by lia. try rewrite Eskl.
    destruct (Z.gtb_spec (g_size gh) len); [reflexivity| lia].
  - zstep. apply RND. unfold k, zk_n. try rewrite !signed_wz in Kb by lia. try rewrite Eskl.
    destruct (Z.gtb_spec (g_size gh) len); [lia| reflexivity].
Qed.

(** [lput_zeros] and [zlen_zrep] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v. *)
Lemma lput_zerosA : forall (l : list Z) k, 0 <= k -> lput l 0 (zrep k 0) = zrep k 0 ++ skipn (Z.to_nat k) l.
Proof using Hclkeep Hcl_errno. intros l k Hk. unfold lput, zrep. cbn [Z.to_nat firstn app]. rewrite repeat_length. reflexivity. Qed.

Lemma zlen_zrepA : forall k v, 0 <= k -> zlen (zrep k v) = k.
Proof using Hlib lz li Hlvi Hfkc Hfki lv_of fk_of Hclkeep Hcl_errno. intros k v Hk. unfold zlen, zrep. rewrite repeat_length. lia. Qed.

Lemma zr_ok_inbA : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof using Hclkeep Hcl_errno. intros g l H Hl. unfold gz_ok in *. destruct g; cbn in *. unfold in_int in *. rewrite Hl. first [ decompose [and] H; repeat (first [assumption | split]); lia | intuition lia ]. Qed.

(** At the first round's gz_comp entry: the machine state, and the handle after the round. *)
Definition zf2_post (g gh : G) (len file : Z) (Σ0 Σ1 : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m : mem) (lo : Z) (j0 j8 j16 : list byte) (x6 : word) : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (u0 u1 u2 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz 0x99464) (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40)) (wz file)
           (wz 0) b2 b3 b4 b5 b6 b7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz 2147450880)
           x6 (wz (zk_n gh len)) (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 48) ≫ 3 + 2147450880))
           (wz ((file + 112) ≫ 3 + 2147450880)) (wz ((file + 136) ≫ 3 + 2147450880)) u3 u4 u5 u6 F fc 0x9a984 m2
    /\ frm0 fc
    /\ ZIA sp tp sv c s m lo file g len Σ0 Σ1 0 (zk_n gh len)
         (zround (set_inb (lput (b_data (g_in gh)) 0 (zrep (zk_n gh len) 0)) gh) (zk_n gh len)) st m2
         [CB 8 j0; CB 8 j8; CB 8 j16; C8 (wz (file + 136)); C8 (wz ((file + 40) ≫ 3 + 2147450880))].

Lemma zr_f2 : forall (g gh : G) (len file : Z) (Σ0 Σc Σ1 : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm m1 : mem) (lo : Z) (j0 j8 j16 j24 : list byte) (q : ptr)
    (u0 u1 u2 a0 b1 b2 b3 b4 b5 b6 b7 x5 x8 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> cells_size sv = 104%nat ->
  ZIA sp tp sv c s m lo file g len Σ0 Σc 0 0 gh st mm (ztc0 j0 j8 j16 j24 file) ->
  g_size gh <> 0 -> s_ain (g_strm gh) = 0 -> 0 < len < 2 ^ 63 -> x_pos (g_x g) + len <= POS_MAX -> 0 < file ->
  file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> lo + 144 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo -> bv_unsigned sp + 16 <= USTACK_TOP ->
  b_ptr (g_in gh) = Some q ->
  env c st m1 (owned (Some gh)) (wz (bv_unsigned sp + -144)) tp lo ->
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned (Some gh)) ->
  incl (cl_live c) (rt_live RT Σ1) -> incl (cl_frames c) (rt_frames RT Σ1) ->
  (length (rt_live RT Σ1) <= length (cl_live c) + length (owned (Some gh)))%nat ->
  frame c st st mm m1 (wz (bv_unsigned sp + -144)) [] ->
  keeps bsegs ((addr q + zk_n gh len, addr q + zlen (b_data (g_in gh)))
                 :: fp_of addr ([(g_self gh, GZ_STATE_SIZE)] ++ zf_rest dblocks iblocks gh)) mm m1 ->
  u8arr bsegs m1 (addr q) (gz_bytes (zrep (zk_n gh len) 0)) ->
  ART RT Σ1 m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (bv_unsigned sp + -144) ->
  rt_frames RT Σ1 = rt_frames RT Σc -> rt_sp0 RT Σ1 = rt_sp0 RT Σc -> rt_vsh RT Σ1 = rt_vsh RT Σc ->
  rt_credit RT Σc <= rt_credit RT Σ1 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σc))%nat ->
  live_keep addr (rt_live RT Σc) (rt_live RT Σ1) (owned (Some gh)) (owned (Some gh)) -> frm0 fc ->
  evt bsegs (zf2_post g gh len file Σ0 Σ1 sp gp tp sv c s st m lo j0 j8 j16 x5)
    (MS (mkR (wz 0x99428) (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40)) a0 b1 b2 b3 b4 b5
             b6 b7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz 2147450880) x5 (wz (zk_n gh len))
             (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 48) ≫ 3 + 2147450880))
             (wz ((file + 112) ≫ 3 + 2147450880)) x8 u3 u4 u5 u6)
        F (ret_pc (wz 0x99428)) fc None m1 (seg_rom bsegs)).
Proof using Hlib lz HKC HC Hlvi Hfkc Hfki lv_of fk_of AF Hzri Hzrd Hlaws client Hclkeep Hcl_errno.
  idtac "MARK-START zr_f2".
  intros g gh len file Σ0 Σc Σ1 sp gp tp sv c s st m mm m1 lo j0 j8 j16 j24 q u0 u1 u2 a0 b1 b2 b3 b4 b5 b6 b7 x5 x8
         u3 u4 u5 u6 F fc Henv0 Hsv HZ Hsz Hain0 Hlen Hpm Hnz Hhi Hsep Hlo Hsp63 Hsp0 Htop Eq Henv1 Hlive1 Hcl1 Hcf1 Hbd1 Hfr1
         Hkp1 Hzero HART1 Hmi1 Hstk1 Efr1 Esp01 Evsh1 Hcr1 Hlv1 Hlk1 Hfc.
  pose proof HZ as (Hzk & (_ & Htp & _) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel' & Hok' & Hfresh'
                    & Hmsg' & Houtk' & _ & _ & _ & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen0).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs. unfold ztc0 in FRt.
  pose proof Hfields as Hfields0.
  destruct Hfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  destruct (F1 Hsz) as (pin & Epin & Einp).
  rewrite Epin in Eq. injection Eq as Eq. subst q.
  assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
  assert (Hk : 0 < zk_n gh len <= len /\ zk_n gh len <= g_size gh).
  { unfold zk_n. destruct (Z.gtb_spec (g_size gh) len); lia. }
  set (k := zk_n gh len) in *.
  assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
  { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  assert (Hlive_o : Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1))
                      ((g_self gh, GZ_STATE_SIZE) :: (pin, zlen (b_data (g_in gh))) :: zf_rest dblocks iblocks gh)).
  { pose proof Hlive1 as L. change (owned (Some gh)) with ((g_self gh, GZ_STATE_SIZE) :: gz_owned dblocks iblocks gh) in L.
    rewrite (zf_owned_split _ _ gh pin Hsz Epin) in L. exact L. }
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ1)).
  { rewrite Efile. exact (Forall_inv Hlive_o). }
  assert (Hinlive : In (inp, zlen (b_data (g_in gh))) (rt_live RT Σ1)).
  { pose proof (Forall_inv (Forall_inv_tail Hlive_o)) as L. cbn [fst snd] in L. rewrite <- Einp in L. exact L. }
  assert (Hlo1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite Esp01, Esp0; exact Hsp0).
  pose proof (af_live_range RT AF Σ1 m1 _ _ HART1 Hinlive) as (Hinp0 & Hinb & _).
  assert (Hrest_lo : Forall (fun iv => snd iv <= lo) (fp_of addr (zf_rest dblocks iblocks gh))).
  { apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv as ([p n] & <- & Hpn). cbn [fst snd].
    pose proof (Forall_inv_tail (Forall_inv_tail Hlive_o)) as L. rewrite Forall_forall in L.
    pose proof (L (p, n) Hpn) as Lp. cbn [fst snd] in Lp.
    pose proof (af_live_range RT AF Σ1 m1 _ _ HART1 Lp) as (_ & Lb & _). lia. }
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  (* what memset kept: the state block, the tail of [in], gz_zero's frame *)
  assert (Hblk1 : agree_on mm m1 file GZ_STATE_SIZE).
  { eapply keeps_agree_iv; [exact Hkp1| right; left; reflexivity| cbn [fst snd]; rewrite <- Efile; lia|].
    cbn [fst snd]. rewrite <- Efile. lia. }
  pose proof (rw_cells_agree bsegs mm m1 _ _ Hhead
                ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hhead1.
  pose proof (rw_cells_agree bsegs mm m1 _ _ Hzs
                ltac:(intros x Hx; apply Hblk1; cbn in Hx; unfold GZ_STATE_SIZE; lia)) as Hzs1.
  assert (FRt1 : rw_cells bsegs m1 (bv_unsigned sp + -144) [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24;
                                                              C8 (wz ((file + 40) ≫ 3 + 2147450880))]).
  { apply (rw_cells_agree bsegs mm m1 _ _ FRt). intros x Hx. eapply Labove; [exact Hfr1| rewrite Esp; lia| exact I]. }
  assert (FRs1 : rw_cells bsegs m1 (bv_unsigned sp + -104) sv).
  { apply (rw_cells_agree bsegs mm m1 _ _ FRs). intros x Hx. eapply Labove; [exact Hfr1| rewrite Esp; lia| exact I]. }
  pose proof Hmem as Hm. destruct Hm as (Hinm & _). specialize (Hinm Hsz).
  rewrite <- (firstn_skipn (Z.to_nat k) (b_data (g_in gh))) in Hinm.
  unfold gz_bytes in Hinm. rewrite map_app in Hinm. apply u8arr_appA in Hinm. destruct Hinm as [HinA HinB].
  assert (EkA : Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat k) (b_data (g_in gh))))) = k)
    by (rewrite length_map, length_firstn; unfold zlen in Hdl; lia).
  rewrite EkA in HinB.
  assert (HinB1 : u8arr bsegs m1 (inp + k) (map (Z_to_bv 8) (skipn (Z.to_nat k) (b_data (g_in gh))))).
  { apply (u8arr_agree bsegs mm m1 _ _ HinB).
    eapply keeps_agree_iv; [exact Hkp1| left; reflexivity| |].
    - rewrite <- Einp. lia.
    - rewrite length_map, length_skipn. unfold zlen in Hdl |- *. rewrite <- Einp. lia. }
  assert (Hin1 : u8arr bsegs m1 inp (gz_bytes (lput (b_data (g_in gh)) 0 (zrep k 0)))).
  { rewrite lput_zerosA by lia. unfold gz_bytes. rewrite map_app. apply (proj2 (u8arr_appA _ _ _ _)). split.
    - rewrite Einp. exact Hzero.
    - rewrite length_map. change (Z.of_nat (length (zrep k 0))) with (zlen (zrep k 0)).
      rewrite zlen_zrepA by lia. exact HinB1. }
  clear Hhead Hzs FRt FRs HinA HinB HinB1 Hzero.
  (* the shadow byte of avail_in after memset *)
  assert (Hb16 : 0 <= (file + 16) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb128 : 0 <= (file + 136) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb136 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σ1 m1 _ _ HART1 Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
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
  (* gz_zero's frame is stack at m1 *)
  assert (HstkF : stk bsegs m1 (bv_unsigned sp + -144) (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells bsegs _ _ _ FRt1) as S1. cbn [cells_size csize Nat.add Z.of_nat] in S1.
    change (Z.of_nat 40) with 40 in S1. replace (bv_unsigned sp + -144 + 40) with (bv_unsigned sp + -104) in S1 by lia.
    pose proof (stk_of_rw_cells bsegs _ _ _ FRs1) as S2. rewrite Hsv in S2. change (Z.of_nat 104) with 104 in S2.
    replace (bv_unsigned sp + -104 + 104) with (bv_unsigned sp) in S2 by lia.
    exact (stk_merge bsegs m1 _ _ _ S1 S2 ltac:(lia)). }
  pose proof (keep_intro _ HstkF) as KstkF. clear HstkF.
  assert (Hsep' : file + 248 <= bv_unsigned sp + -144) by (unfold GZ_STATE_SIZE in Hsep; lia).
  pose proof (munch_refl [(file, file + 184); (bv_unsigned sp + -144, bv_unsigned sp)] m1) as MUc.
  pose proof (wmono_refl bsegs m1) as WMc.
  replace (ret_pc (wz 0x99428)) with (wz 0x99428) by (apply bv_eq; vm_compute; reflexivity).
  (* lb a0,0(s8); bnez *)
  zstep. zstep. first [if_lit | br K1].
  (* B: sw s7,0(s2): avail_in = n (A: add a0,s1,136; sw s5,0(s2)) *)
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m1a end.
  unfold keep in KART1.
  pose proof (art_live_frame_store RT AF Σ1 m1 m1a file GZ_STATE_SIZE file (file + 184) (bv_unsigned sp + -144)
                (bv_unsigned sp) KART1 Hin ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) ltac:(lia) ltac:(lia) MUc WMc)
    as HART1a.
  pose proof (keep_intro _ KART1) as KART1'. clear KART1.
  pose proof (af_acc_live RT AF Σ1 m1a _ _ HART1a Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte m1a _ _ (file + 136) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 136) 8 ltac:(lia)); lia) ltac:(lia)) as SH128.
  pose proof (acc_zero_byte m1a _ _ (file + 48) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 48) 8 ltac:(lia)); lia) ltac:(lia)) as SH48a.
  clear Hacc HART1a.
  pose proof (bytes_at_ov_read bsegs m1a _ _ 0 1 SH128 ltac:(cbn; lia)) as RD128.
  rewrite Z.add_0_r in RD128. cbn [firstn skipn] in RD128. clear SH128.
  pose proof (bytes_at_ov_read bsegs m1a _ _ 0 1 SH48a ltac:(cbn; lia)) as RD48a.
  rewrite Z.add_0_r in RD48a. cbn [firstn skipn] in RD48a. clear SH48a.
  (* B: lbu a0,0(s9); bnez a0 (in's shadow again, after memset and the store) *)
  zstep. zstep. first [if_lit | br K3].
  (* B: add a0,s0,136; srl s11,a0,3; add s11,s11,s5; lbu a1,0(s11); bnez *)
  zstep. zstep. try rewrite (Z.mod_small (file + 136) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep. zstep. first [if_lit | br K2].
  (* sd a0,24(sp); ld a0,0(s3); sd a0,136(s1): next_in = in *)
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
  (* mv a0,s1; jal gz_comp *)
  zstep. zstep.
  unfold keep in KART1'.
  pose proof (keep_intro _ KART1') as KART1. clear KART1'.
  unfold keep in Kenv1, Kfr1, Kfr', KART1, Kkp1, KHin1, Kmem, Kz, Krel, Kenv0, KstkF.
  set (g1 := set_inb (lput (b_data (g_in gh)) 0 (zrep k 0)) gh).
  set (g2 := zround g1 k).
  assert (Elen : zlen (lput (b_data (g_in gh)) 0 (zrep k 0)) = zlen (b_data (g_in gh)))
    by (apply lput_lenA; [lia| rewrite zlen_zrepA by lia; lia]).
  assert (Hinlo : inp + zlen (b_data (g_in gh)) <= lo) by lia.
  assert (Hin2 : u8arr bsegs m2 inp (gz_bytes (lput (b_data (g_in gh)) 0 (zrep k 0)))).
  { eapply u8arr_transport; [exact KHin1| exact MUc| exact WMc|]. unfold gz_bytes. rewrite length_map.
    cbn [disjoint_from]. unfold zlen in Elen, Hdl, Hinlo. split; [clear - Elen Hdl Hsep_in; lia| split; [lia| exact I]]. }
  assert (Hk12 : keeps bsegs (zf_rest_ivs addr dblocks iblocks gh) mm m2).
  { apply (keeps_trans bsegs _ mm m1 m2).
    - eapply keeps_sub; [exact Kkp1|]. apply not_outside_sub.
      apply Forall_cons.
      + exists (addr (g_self gh), addr (g_self gh) + GZ_STATE_SIZE). split; [right; left; reflexivity|].
        cbn [fst snd]. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [| lia]. right. right. exact Hiv.
    - eapply disj_all_keeps; [exact MUc| exact WMc|]. unfold disj_all, zf_rest_ivs. apply Forall_cons.
      + cbn [fst snd disjoint_from]. rewrite <- Efile. unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB.
        split; [lia| split; [lia| exact I]].
      + apply Forall_forall. intros iv Hiv.
        pose proof (zf_rest_sep _ _ _ gh pin iv Hsz Epin Hdisj Hiv) as D.
        rewrite Forall_forall in Hrest_lo. pose proof (Hrest_lo iv Hiv) as Hlo_iv.
        cbn [disjoint_from] in D |- *. rewrite <- Efile in D. destruct D as (D1 & _).
        unfold GZ_OFF_STRM, ZSTREAM_PUB in D1. split; [lia| split; [lia| exact I]]. }
  assert (Hrel2 : gz_relA m2 file g2).
  { rewrite Efile.
    eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m2 gh g2 nxt inp outp start skip ni inp no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    - exact Hsz.
    - exact Hfields0.
    - exact Kmem.
    - rewrite <- Efile. exact Kz.
    - exact Hdisj.
    - exact Hrng.
    - exact Hk12.
    - rewrite <- Efile. exact Hhead1.
    - rewrite <- Efile. exact Hzs1.
    - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
      { intros _. cbn. lia. }
      { intros _. split; [intros _; cbn; left; split; [lia| split; [lia| lia]]
                         | intros E; exfalso; exact (Hsz E)]. }
    - exact Hin2.
    - intros _. exists 0. split; [reflexivity|]. split; [lia|]. cbn. rewrite Elen, Hdl. lia.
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
  pose proof (art_live_frame_store RT AF Σ1 m1 m2 file GZ_STATE_SIZE file (file + 184) (bv_unsigned sp + -144)
                (bv_unsigned sp) KART1 Hin ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) ltac:(lia) ltac:(lia) MUc WMc)
    as HART2.
  assert (Eowngh : owned (Some gh)
                   = [(g_self gh, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in gh))) :: zf_rest dblocks iblocks gh).
  { change (owned (Some gh)) with ((g_self gh, GZ_STATE_SIZE) :: gz_owned dblocks iblocks gh).
    rewrite (zf_owned_split _ _ gh pin Hsz Epin). reflexivity. }
  assert (Eown : owned (Some g2)
                 = [(g_self gh, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in gh))) :: zf_rest dblocks iblocks gh).
  { change (owned (Some g2)) with ((g_self g2, GZ_STATE_SIZE) :: gz_owned dblocks iblocks g2).
    rewrite (zf_owned_split _ _ g2 pin Hsz Epin).
    replace (zlen (b_data (g_in g2))) with (zlen (b_data (g_in gh))) by exact (eq_sym Elen). reflexivity. }
  assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some gh))))
    by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
  (* env at sp at m1 (the frame is stack), then the stores, then env at sp - 144 again *)
  pose proof (Lpop c st m1 (owned (Some gh)) sp (wz (bv_unsigned sp + -144)) tp lo s m (owned (Some g)) Kenv1 Kenv0
                ltac:(rewrite Esp; lia) ltac:(rewrite Esp; exact KstkF)) as HenvS1.
  destruct (Lown c st m1 m2 (owned (Some gh)) sp tp lo HenvS1) as [HenvS2 Hf2].
  { eapply munch_weaken; [| exact MUc]. intros x [Hx1 Hx2]. cbn [outside]. split; [| split; [| exact I]].
    - pose proof (outside_mem _ _ _ x Hin_b Hx2). lia.
    - first [clear - Hx1 Hlo; lia | lia]. }
  { exact WMc. }
  { assumption. }
  pose proof (Lpush c st m2 m2 (owned (Some gh)) sp (wz (bv_unsigned sp + -144)) tp lo HenvS2 ltac:(rewrite Esp; lia)
                ltac:(apply munch_refl) (wmono_refl bsegs m2) ltac:(assumption)) as Henv2.
  apply evt_done. unfold zf2_post. exists m2. do 15 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split.
  { split; [exact Edir|]. split; [cbn; lia|]. split; [unfold gz_used in Eu |- *; cbn; lia|].
    split; [intros _; exists 0; reflexivity|].
    split; [intros _ _; cbn; unfold in_off; cbn; lia|]. split; [exact Esk|]. split; [exact Esk0|].
    split; [intros _; exists 0; reflexivity|]. split; [intros H; exact (Ewant H)|]. split; [exact Eskp| exact Elen0]. }
  split; [split; [rewrite Eown, <- Eowngh; exact Henv2|]|].
  { split; [exact Htp|]. split; [rewrite Eown, <- Eowngh; exact Hlive1|]. split; [exact Hcl1|].
    split; [exact Hcf1| rewrite Eown, <- Eowngh; exact Hbd1]. }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr' (Lmono _ _ _ _ _ sp sp [] ERRNO_IV (Ltrans _ _ _ _ _ _ _ _ _
                   (Lmono _ _ _ _ _ sp _ [] [] Kfr1 ltac:(rewrite Esp; lia) (fun x H => H)) Hf2)
                   ltac:(lia) (fun x H => I)))|].
  split; [reflexivity|]. split; [exact FRt1|]. split; [exact FRs1|].
  split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
  split; [exact Hrel2|].
  split; [apply zr_ok_roundA; [exact (zr_ok_inbA gh _ Hok' Elen)| lia]|].
  split; [split; [intros E; exfalso; exact (Hsz E)| exact (proj2 Hfresh')]|].
  split; [exact Hmsg'|]. split; [exact Houtk'|].
  split; [exact HART2|]. split; [assumption|]. split; [exact Hstk1|].
  split; [rewrite Efr1; exact Efr|]. split; [rewrite Esp01; exact Esp0|].
  split; [destruct VC as [Ev Hc0]; split; [congruence| exact Hc0]|].
  assert (Herr2 : errno_cellA m2).
  { refine (errno_munch m1 m2 _ (errno_frame _ _ _ _ _ _ Kfr1 Herrno) MUc WMc _).
    pose proof (errno_far Σ1 m1 file GZ_STATE_SIZE KART1 Hin) as Hfar.
    pose proof (af_sp0_range RT AF Σ1 m1 KART1) as Hr.
    cbn [disjoint_from]. unfold GZ_STATE_SIZE, ERRNO_IV, TP_A, SEGTOP_A in *. split; [lia| split; [lia| exact I]]. }
  (* the round moves its [k] zeros from the zeros to come into the pending input *)
  assert (Hcr2 : rt_credit RT Σ0 - CZ + (PhiN g2 + (C + KC) * (len - 0 - k)) <= rt_credit RT Σ1).
  { assert (HW2 : PhiN g2 + (C + KC) * (len - k) <= PhiN g1 + (C + KC) * len).
    { unfold g2. apply zr_W_roundA; [lia|]. change (s_ain (g_strm g1)) with (s_ain (g_strm gh)). lia. }
    change (PhiN g1) with (PhiN gh) in HW2. lia. }
  split; [exact Hcr2|]. split; [lia|].
  split; [rewrite Eown, <- Eowngh; exact (live_keep_trans _ _ _ _ _ _ _ Hlkc Hlk1)| exact Herr2].
Qed.

Lemma swrap32_idZ : forall v, 0 <= v < 2 ^ 31 -> bv_swrap 32 v = v.
Proof.
  idtac "MARK-START swrap32_idZ".
  intros v Hv. unfold bv_swrap, bv_wrap.
  change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** A round's handle after its gz_comp: the [k] zeros consumed, x.pos [k] further and [k] off skip. *)
Definition zupd (gh : G) (k : Z) : G := set_skip14 (g_skip gh - k) (set_pos (x_pos (g_x gh) + k) gh).

Lemma zupd_ok : forall (gh : G) k, gz_ok gh -> - POS_MAX <= x_pos (g_x gh) + k <= POS_MAX ->
  0 <= g_skip gh - k < 2 ^ 63 -> gz_ok (zupd gh k).
Proof.
  idtac "MARK-START zupd_ok".
  intros gh k H H1 H2. unfold zupd, set_skip14. unfold gz_ok in *. destruct gh; cbn in *. unfold in_int in *.
  first [ decompose [and] H; repeat (first [assumption | split]); lia | intuition lia ].
Qed.

(** From a loop round's gz_comp return at 0x89e0c (0 back, avail_in 0): x.pos + n, skip - n, each behind its
    check, to the [bne] at 0x89e54 (old skip in a2, n in a1). *)
Lemma zr_upd2 : forall (g gh : G) (len file d k : Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm : mem) (lo : Z) (tcs : list cell)
    (ra' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32),
  ZIA sp tp sv c s m lo file g len Σ0 Σc d k gh st mm tcs ->
  s_ain (g_strm gh) = 0 -> g_size gh <> 0 -> 0 < k <= len - d -> k < 2 ^ 31 -> 0 <= d -> len < 2 ^ 63 ->
  x_pos (g_x g) + len <= POS_MAX -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo ->
  lo + 144 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs
    (fun ms => exists (mm2 : mem) (a0v a2v a3v a4v : word),
       ms = MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40)) a0v (wz (len - d - k))
                    a2v a3v a4v b5 b6 b7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880))
                    (wz (file + 16)) (wz k) (wz ((file + 144) ≫ 3 + 2147450880))
                    (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
                    (wz ((file + 136) ≫ 3 + 2147450880)) u3 u4 u5 u6)
               F (wz 0x995c0) fc None mm2 (seg_rom bsegs)
       /\ ZIA sp tp sv c s m lo file g len Σ0 Σc (d + k) 0 (zupd gh k) st mm2 tcs)
    (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40)) (gzw 0) b1 b2 b3 b4 b5 b6
             b7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880)) (wz (file + 16))
             (wz k) (wz ((file + 144) ≫ 3 + 2147450880))
             (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
             (wz ((file + 136) ≫ 3 + 2147450880)) u3 u4 u5 u6)
        F (ret_pc (wz 0x99550)) fc None mm (seg_rom bsegs)).
Proof using Hlib lz HKC HC Hlvi Hfkc Hfki lv_of fk_of AF Hzri Hzrd Hlaws client Hclkeep Hcl_errno.
  idtac "MARK-START zr_upd2".
  intros g gh len file d k Σ0 Σc sp gp tp sv c s st m mm lo tcs ra' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F fc
         HZ Hain0 Hsz Hk Hk31 Hd0 Hlen Hpm Hnz Hhi Hsep Hlo Hsp63.
  pose proof HZ as (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  rewrite Hain0 in Hzs.
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)).
  { rewrite Efile. inversion Hlive; assumption. }
  assert (Hb16 : 0 <= (file + 16) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb112 : 0 <= (file + 112) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb136 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  pose proof (acc_zero_byte mm _ _ (file + 16) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 16) 8 ltac:(lia)); lia) ltac:(lia)) as SH16.
  pose proof (acc_zero_byte mm _ _ (file + 112) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH112.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH16 ltac:(cbn; lia)) as RD16.
  rewrite Z.add_0_r in RD16. cbn [firstn skipn] in RD16.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH112 ltac:(cbn; lia)) as RD112.
  rewrite Z.add_0_r in RD112. cbn [firstn skipn] in RD112.
  clear SH136 SH16 SH112.
  pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
  pose proof (keep_intro _ Hfr') as Kfr. clear Hfr'.
  pose proof Hfields as (_ & _ & _ & _ & _ & Eskm & _).
  assert (Eskl : skip = len - d) by lia.
  pose proof (keep_intro _ Hfields) as Kfields. clear Hfields.
  pose proof (keep_intro _ Hmem) as Kmem. clear Hmem.
  pose proof (keep_intro _ Hz) as Kz. clear Hz.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Herrno) as Kerr. clear Herrno.
  pose proof (keep_intro _ FRt) as KFRt. clear FRt.
  pose proof (keep_intro _ FRs) as KFRs. clear FRs.
  pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl bsegs mm) as WMs.
  replace (ret_pc (wz 0x99550)) with (wz 0x99550) by (apply bv_eq; vm_compute; reflexivity).
  (* lb a1,0(s8); bnez a1; lbu a1,0(s5); bnez a1 *)
  zstep. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  (* B: lw a1,0(s2); ld a3,0(s6); subw a1,s7,a1; sll a1,a1,32; srl a1,a1,32 *)
  zstep. zstep. zstep. zstep. zstep.
  replace (bv_unsigned (sx32 (wz 0))) with 0 by (vm_compute; reflexivity).
  rewrite Z.sub_0_r, (swrap32_idZ k) by lia.
  rewrite (Z.mod_small k 18446744073709551616) by lia. rewrite (Z.mod_small k 4294967296) by lia.
  (* B (UBSan): add a2,a3,a1; slt a3,a2,a3; slti a4,a1,0; bne a4,a3 (x.pos + n overflows: the trap) *)
  assert (Hpk : - POS_MAX <= x_pos (g_x gh) + k <= POS_MAX) by lia.
  assert (Hpk0 : - POS_MAX <= x_pos (g_x gh) <= POS_MAX) by lia.
  unfold POS_MAX in Hpk, Hpk0.
  zstep. zstep. zstep. zstep. brf Kv1; [utrap_close Kv1 | ].
  (* B: lbu a3,0(s5); bnez a3 (x.pos's shadow again) *)
  zstep. zstep. first [if_lit | br K5].
  (* B: sd a2,0(s6): x.pos + n *)
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m1 end.
  unfold keep in KART.
  pose proof (art_live_store RT AF Σc mm m1 file GZ_STATE_SIZE file (file + 184) KART Hin ltac:(lia)
                ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART1.
  pose proof (keep_intro _ KART) as KART0. clear KART.
  pose proof (af_acc_live RT AF Σc m1 _ _ HART1 Hin) as (_ & Hacc1). unfold GZ_STATE_SIZE in Hacc1.
  pose proof (acc_zero_byte m1 _ _ (file + 112) Hacc1 ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH112b.
  clear Hacc1 HART1.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH112b ltac:(cbn; lia)) as RD112b.
  rewrite Z.add_0_r in RD112b. cbn [firstn skipn] in RD112b. clear SH112b.
  (* B: lbu a2,0(s10); bnez a2 *)
  zstep. zstep. first [if_lit | br K3].
  (* B (UBSan): ld a2,0(s4); sgtz a3,a1; sub a1,a2,a1; slt a2,a1,a2; bne a3,a2 (skip - n overflows: the trap) *)
  zstep. zstep. zstep. zstep. zstep. brf Kv2; [utrap_close Kv2 | ].
  (* B: lbu a2,0(s10); bnez a2 (skip's shadow again) *)
  zstep. zstep. first [if_lit | br K6].
  (* B: sd a1,0(s4); li a2,-1; beq a0,a2 *)
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
  zstep. zstep. rewrite gzw_wz. first [if_lit | br K4].
  rewrite Eskl.
  unfold keep in KART0, Kenv, Kfr, Kz, Krel, Kerr, Kfields, Kmem.
  try replace (x_pos (g_x gh) + k) with (x_pos (g_x gh) + k) in Hhead by lia.
  try replace (k + x_pos (g_x gh)) with (x_pos (g_x gh) + k) in Hhead by lia.
  try replace (skip + - k) with (len - d - k) in Hhead by lia.
  try replace (skip - k) with (len - d - k) in Hhead by lia.
  try rewrite Eskl in Hhead.
  try replace (len - d + - k) with (len - d - k) in Hhead by lia.
  set (g2 := zupd gh k).
  pose proof Kfields as Hfields0.
  destruct Kfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  destruct (F1 Hsz) as (pin & Epin & Einp).
  assert (Hrel2 : gz_relA m2 file g2).
  { rewrite Efile.
    eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m2 gh g2 nxt inp outp start (len - d - k) ni ni no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    - exact Hsz.
    - exact Hfields0.
    - exact Kmem.
    - rewrite <- Efile. exact Kz.
    - exact Hdisj.
    - exact Hrng.
    - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
      eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      rewrite <- Efile in Hx. split; [lia| exact I].
    - rewrite <- Efile. lazymatch type of Hhead with ?T => idtac end. first [exact Hhead| lazymatch type of Hhead with ?T => fail "HHEAD" T end].
    - rewrite <- Efile. unfold GZ_OFF_STRM, zs_head. change (s_ain (g_strm g2)) with (s_ain (g_strm gh)).
      rewrite Hain0. exact Hzs.
    - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj _ (conj F7 (conj F8 F9)))))))).
      cbn. lia.
    - pose proof Kmem as (Hinb & _).
      assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      eapply u8arr_transport; [exact (Hinb Hsz)| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl. clear - Hsep_in Hdl; lia.
    - intros E. exfalso. apply E. exact Hain0.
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
  pose proof (art_live_store RT AF Σc mm m2 file GZ_STATE_SIZE file (file + 184) KART0 Hin ltac:(lia)
                ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART3.
  assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some gh))))
    by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
  destruct (Lown c st mm m2 _ (wz (bv_unsigned sp + -144)) tp lo Kenv) as [Henv2 Hf2].
  { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
    pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
  { exact WMs. }
  { assumption. }
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; unfold GZ_STATE_SIZE in *; lia).
  assert (Herr2 : errno_cellA m2).
  { refine (errno_munch mm m2 _ Kerr MUs WMs _).
    cbn [disjoint_from]. split; [| exact I].
    pose proof (errno_far Σc mm file GZ_STATE_SIZE KART0 Hin) as Hfar. unfold GZ_STATE_SIZE in *. lia. }
  apply evt_done. exists m2, (wz 0). do 3 eexists. split; [reflexivity|].
  split.
  { split; [exact Edir|]. split; [cbn; lia|].
    split; [unfold gz_used; cbn [g2 zupd set_skip14 set_seek set_skip set_pos g_x x_pos g_seek g_skip];
            destruct (g_skip gh - k =? 0) eqn:Ez; cbn; [lia| apply Z.eqb_neq in Ez; lia]|].
    split; [exact Hsr|]. split; [exact Hrr|]. split; [exact Esk|]. split; [exact Esk0|].
    split; [exact Esrc|]. split; [exact Ewant|]. split; [cbn; lia| exact Elen]. }
  split; [split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf2 ltac:(rewrite Esp; lia) (fun x H => I)))|].
  split; [exact Htcs|].
  unfold keep in KFRt, KFRs.
  split; [eapply (rw_cells_transport bsegs _ mm m2); [exact KFRt| exact MUs| exact WMs|];
          cbn [disjoint_from]; rewrite Htcs; change (Z.of_nat 40) with 40; unfold GZ_STATE_SIZE in *; split; [lia| exact I]|].
  split; [eapply (rw_cells_transport bsegs _ mm m2); [exact KFRs| exact MUs| exact WMs|];
          cbn [disjoint_from]; unfold GZ_STATE_SIZE in *; split; [lia| exact I]|].
  split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
  split; [exact Hrel2|].
  split; [apply zupd_ok; [exact Hok'| cbn; lia| cbn; lia]|].
  split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|].
  split; [exact HART3|]. split; [assumption|]. split; [exact Hstk|].
  split; [exact Efr|]. split; [exact Esp0|]. split; [exact VC|].
  split; [change (PhiN g2) with (PhiN gh); replace (len - (d + k) - 0) with (len - d - k) by lia; exact Hcrc|].
  split; [exact Hlvc|]. split; [exact Hlkc| exact Herr2].
Qed.

(** The loop head at 0x89db8. *)
Lemma zr_upd1 : forall (g gh : G) (len file d k : Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm : mem) (lo : Z) (tcs : list cell)
    (ra' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 y6 y7 : word) (F : bvmap 5 word) (fc : bv 32),
  ZIA sp tp sv c s m lo file g len Σ0 Σc d k gh st mm tcs ->
  s_ain (g_strm gh) = 0 -> g_size gh <> 0 -> 0 < k <= len - d -> k < 2 ^ 31 -> 0 <= d -> len < 2 ^ 63 ->
  x_pos (g_x g) + len <= POS_MAX -> 0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo ->
  lo + 144 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs
    (fun ms => exists (mm2 : mem) (a0v a2v a3v a4v : word),
       ms = MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40)) a0v (wz (len - d - k))
                    a2v a3v a4v b5 b6 b7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880))
                    (wz (file + 16)) (wz k) (wz ((file + 144) ≫ 3 + 2147450880))
                    (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
                    (wz ((file + 136) ≫ 3 + 2147450880)) u3 u4 u5 u6)
               F (wz 0x994e0) fc None mm2 (seg_rom bsegs)
       /\ ZIA sp tp sv c s m lo file g len Σ0 Σc (d + k) 0 (zupd gh k) st mm2 tcs)
    (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40)) (gzw 0) b1 b2 b3 b4 b5 b6
             b7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz 2147450880) y6
             (wz k) (wz ((file + 144) ≫ 3 + 2147450880))
             (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
             (wz ((file + 136) ≫ 3 + 2147450880)) u3 u4 u5 u6)
        F (ret_pc (wz 0x99464)) fc None mm (seg_rom bsegs)).
Proof using Hlib lz HKC HC Hlvi Hfkc Hfki lv_of fk_of AF Hzri Hzrd Hlaws client Hclkeep Hcl_errno.
  idtac "MARK-START zr_upd1".
  intros g gh len file d k Σ0 Σc sp gp tp sv c s st m mm lo tcs ra' u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 y6 y7 F fc
         HZ Hain0 Hsz Hk Hk31 Hd0 Hlen Hpm Hnz Hhi Hsep Hlo Hsp63.
  pose proof HZ as (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold GZ_OFF_STRM, zs_head in Hzs.
  rewrite Hain0 in Hzs.
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σc)).
  { rewrite Efile. inversion Hlive; assumption. }
  assert (Hb16 : 0 <= (file + 16) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb112 : 0 <= (file + 112) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  assert (Hb136 : 0 <= (file + 144) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; unfold GZ_STATE_SIZE in Hhi; lia. }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hin) as (_ & Hacc). unfold GZ_STATE_SIZE in Hacc.
  pose proof (acc_zero_byte mm _ _ (file + 144) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 144) 8 ltac:(lia)); lia) ltac:(lia)) as SH136.
  pose proof (acc_zero_byte mm _ _ (file + 16) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 16) 8 ltac:(lia)); lia) ltac:(lia)) as SH16.
  pose proof (acc_zero_byte mm _ _ (file + 112) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH112.
  clear Hacc.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH136 ltac:(cbn; lia)) as RD136.
  rewrite Z.add_0_r in RD136. cbn [firstn skipn] in RD136.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH16 ltac:(cbn; lia)) as RD16.
  rewrite Z.add_0_r in RD16. cbn [firstn skipn] in RD16.
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH112 ltac:(cbn; lia)) as RD112.
  rewrite Z.add_0_r in RD112. cbn [firstn skipn] in RD112.
  clear SH136 SH16 SH112.
  pose proof (keep_intro _ Henv') as Kenv. clear Henv'.
  pose proof (keep_intro _ Hfr') as Kfr. clear Hfr'.
  pose proof Hfields as (_ & _ & _ & _ & _ & Eskm & _).
  assert (Eskl : skip = len - d) by lia.
  pose proof (keep_intro _ Hfields) as Kfields. clear Hfields.
  pose proof (keep_intro _ Hmem) as Kmem. clear Hmem.
  pose proof (keep_intro _ Hz) as Kz. clear Hz.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Herrno) as Kerr. clear Herrno.
  pose proof (keep_intro _ FRt) as KFRt. clear FRt.
  pose proof (keep_intro _ FRs) as KFRs. clear FRs.
  pose proof (munch_refl [(file, file + 184)] mm) as MUs. pose proof (wmono_refl bsegs mm) as WMs.
  replace (ret_pc (wz 0x99464)) with (wz 0x99464) by (apply bv_eq; vm_compute; reflexivity).
  (* lb a1,0(s8); bnez a1; lbu a1,0(s7); bnez a1 *)
  assert (E16m : (file + 16) mod 18446744073709551616 = file + 16) by (apply Z.mod_small; unfold GZ_STATE_SIZE in Hhi; lia).
  pose proof RD16 as RD16m. rewrite <- E16m in RD16m.
  idtac "U1-a". zstep. zstep. first [if_lit | br K1].
  (* B: add s6,s0,16; srl a1,s6,3; add s5,a1,s5; lbu a1,0(s5); bnez a1 *)
  zstep. zstep. zstep.
  try rewrite E16m.
  zstep. zstep. first [if_lit | br K2].
  idtac "U1-b".
  (* B: lw a1,0(s2); ld a3,0(s6); subw a1,s7,a1; sll a1,a1,32; srl a1,a1,32 *)
  zstep. zstep. zstep. zstep. zstep.
  replace (bv_unsigned (sx32 (wz 0))) with 0 by (vm_compute; reflexivity).
  rewrite Z.sub_0_r, (swrap32_idZ k) by lia.
  rewrite (Z.mod_small k 18446744073709551616) by lia. rewrite (Z.mod_small k 4294967296) by lia.
  (* B (UBSan): add a2,a3,a1; slt a3,a2,a3; slti a4,a1,0; bne a4,a3 (x.pos + n overflows: the trap) *)
  assert (Hpk : - POS_MAX <= x_pos (g_x gh) + k <= POS_MAX) by lia.
  assert (Hpk0 : - POS_MAX <= x_pos (g_x gh) <= POS_MAX) by lia.
  unfold POS_MAX in Hpk, Hpk0.
  zstep. zstep. zstep. zstep. brf Kv1; [utrap_close Kv1 | ].
  (* B: lbu a3,0(s5); bnez a3 (x.pos's shadow again) *)
  zstep. zstep. first [if_lit | br K5].
  (* B: sd a2,0(s6): x.pos + n *)
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m1 end.
  unfold keep in KART.
  pose proof (art_live_store RT AF Σc mm m1 file GZ_STATE_SIZE file (file + 184) KART Hin ltac:(lia)
                ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART1.
  pose proof (keep_intro _ KART) as KART0. clear KART.
  pose proof (af_acc_live RT AF Σc m1 _ _ HART1 Hin) as (_ & Hacc1). unfold GZ_STATE_SIZE in Hacc1.
  pose proof (acc_zero_byte m1 _ _ (file + 112) Hacc1 ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (file + 112) 8 ltac:(lia)); lia) ltac:(lia)) as SH112b.
  clear Hacc1 HART1.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH112b ltac:(cbn; lia)) as RD112b.
  rewrite Z.add_0_r in RD112b. cbn [firstn skipn] in RD112b. clear SH112b.
  (* B: lbu a2,0(s10); bnez a2 *)
  zstep. zstep. first [if_lit | br K3].
  (* B (UBSan): ld a2,0(s4); sgtz a3,a1; sub a1,a2,a1; slt a2,a1,a2; bne a3,a2 (skip - n overflows: the trap) *)
  zstep. zstep. zstep. zstep. zstep. brf Kv2; [utrap_close Kv2 | ].
  (* B: lbu a2,0(s10); bnez a2 (skip's shadow again) *)
  zstep. zstep. first [if_lit | br K6].
  (* B: li a2,-1; sd a1,0(s4); beq a0,a2 *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
  zstep. rewrite gzw_wz. first [if_lit | br K4].
  idtac "U1-c".
  rewrite Eskl.
  unfold keep in KART0, Kenv, Kfr, Kz, Krel, Kerr, Kfields, Kmem.
  try replace (x_pos (g_x gh) + k) with (x_pos (g_x gh) + k) in Hhead by lia.
  try replace (k + x_pos (g_x gh)) with (x_pos (g_x gh) + k) in Hhead by lia.
  try replace (skip + - k) with (len - d - k) in Hhead by lia.
  try replace (skip - k) with (len - d - k) in Hhead by lia.
  try rewrite Eskl in Hhead.
  try replace (len - d + - k) with (len - d - k) in Hhead by lia.
  set (g2 := zupd gh k).
  pose proof Kfields as Hfields0.
  destruct Kfields as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
  destruct (F1 Hsz) as (pin & Epin & Einp).
  assert (Hrel2 : gz_relA m2 file g2).
  { rewrite Efile.
    eapply (gz_rel_zin bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri
             mm m2 gh g2 nxt inp outp start (len - d - k) ni ni no ti to how eof past rst ao pad0 pad1 p1 p2
             nxt start skip no how eof past rst ao).
    - exact Hsz.
    - exact Hfields0.
    - exact Kmem.
    - rewrite <- Efile. exact Kz.
    - exact Hdisj.
    - exact Hrng.
    - eapply zf_hzin_keeps; [exact Hsz| exact Epin| exact Hdisj| | exact WMs].
      eapply munch_weaken; [| exact MUs]. intros x Hx. cbn in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      rewrite <- Efile in Hx. split; [lia| exact I].
    - rewrite <- Efile. lazymatch type of Hhead with ?T => idtac end. first [exact Hhead| lazymatch type of Hhead with ?T => fail "HHEAD" T end].
    - rewrite <- Efile. unfold GZ_OFF_STRM, zs_head. change (s_ain (g_strm g2)) with (s_ain (g_strm gh)).
      rewrite Hain0. exact Hzs.
    - refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj _ (conj F7 (conj F8 F9)))))))).
      cbn. lia.
    - pose proof Kmem as (Hinb & _).
      assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
      assert (Hsep_in : file + 248 <= inp \/ inp + 2 * g_size gh <= file).
      { pose proof Hdisj as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (zf_owned_split _ _ gh pin Hsz Epin) in D.
        cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
        rewrite <- Efile, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
      eapply u8arr_transport; [exact (Hinb Hsz)| exact MUs| exact WMs|]. unfold gz_bytes. rewrite length_map. cbn.
      split; [| exact I]. unfold zlen in Hdl. clear - Hsep_in Hdl; lia.
    - intros E. exfalso. apply E. exact Hain0.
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
  pose proof (art_live_store RT AF Σc mm m2 file GZ_STATE_SIZE file (file + 184) KART0 Hin ltac:(lia)
                ltac:(unfold GZ_STATE_SIZE; lia) MUs WMs) as HART3.
  assert (Hin_b : In (file, file + 248) (fp_of addr (owned (Some gh))))
    by (cbn [GzContracts.owned gz_allocs fp_of map fst snd]; left; rewrite Efile; reflexivity).
  destruct (Lown c st mm m2 _ (wz (bv_unsigned sp + -144)) tp lo Kenv) as [Henv2 Hf2].
  { eapply munch_weaken; [| exact MUs]. intros x [_ Hx]. split; [| exact I].
    pose proof (outside_mem _ _ _ x Hin_b Hx). lia. }
  { exact WMs. }
  { assumption. }
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; unfold GZ_STATE_SIZE in *; lia).
  assert (Herr2 : errno_cellA m2).
  { refine (errno_munch mm m2 _ Kerr MUs WMs _).
    cbn [disjoint_from]. split; [| exact I].
    pose proof (errno_far Σc mm file GZ_STATE_SIZE KART0 Hin) as Hfar. unfold GZ_STATE_SIZE in *. lia. }
  apply evt_done. exists m2, (wz 0). do 3 eexists. split; [reflexivity|].
  split.
  { split; [exact Edir|]. split; [cbn; lia|].
    split; [unfold gz_used; cbn [g2 zupd set_skip14 set_seek set_skip set_pos g_x x_pos g_seek g_skip];
            destruct (g_skip gh - k =? 0) eqn:Ez; cbn; [lia| apply Z.eqb_neq in Ez; lia]|].
    split; [exact Hsr|]. split; [exact Hrr|]. split; [exact Esk|]. split; [exact Esk0|].
    split; [exact Esrc|]. split; [exact Ewant|]. split; [cbn; lia| exact Elen]. }
  split; [split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf2 ltac:(rewrite Esp; lia) (fun x H => I)))|].
  split; [exact Htcs|].
  unfold keep in KFRt, KFRs.
  split; [eapply (rw_cells_transport bsegs _ mm m2); [exact KFRt| exact MUs| exact WMs|];
          cbn [disjoint_from]; rewrite Htcs; change (Z.of_nat 40) with 40; unfold GZ_STATE_SIZE in *; split; [lia| exact I]|].
  split; [eapply (rw_cells_transport bsegs _ mm m2); [exact KFRs| exact MUs| exact WMs|];
          cbn [disjoint_from]; unfold GZ_STATE_SIZE in *; split; [lia| exact I]|].
  split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
  split; [exact Hrel2|].
  split; [apply zupd_ok; [exact Hok'| cbn; lia| cbn; lia]|].
  split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|].
  split; [exact HART3|]. split; [assumption|]. split; [exact Hstk|].
  split; [exact Efr|]. split; [exact Esp0|]. split; [exact VC|].
  split; [change (PhiN g2) with (PhiN gh); replace (len - (d + k) - 0) with (len - d - k) by lia; exact Hcrc|].
  split; [exact Hlvc|]. split; [exact Hlkc| exact Herr2].
Qed.

(** The loop head at 0x89db8. *)
Definition zlh (sp gp tp : word) (file : Z) (mm : mem) : machine_state -> Prop :=
  fun ms => exists (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880)) (wz (file + 16))
                 s5v (wz ((file + 144) ≫ 3 + 2147450880))
                 (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
                 (wz ((file + 136) ≫ 3 + 2147450880)) t3 t4 t5 t6)
            F (wz 0x994fc) fc None mm (seg_rom bsegs)
    /\ frm0 fc.

Ltac showpc := match goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => idtac "PC" pc | |- ?G => idtac "GOAL-OTHER" end.

Lemma zr_lsetup : forall (g gh : G) (len file d k L : Z) (Σ0 Σc : rts RT) (sp gp tp : word) (sv : list cell) (c : Cl)
    (s st : St) (m mm : mem) (lo : Z) (j0 j8 j16 : list byte)
    (ra' u0 u1 u2 a0 a2v a3 a4 b5 b6 b7 u3 u4 u5 u6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (owned (Some g)) sp tp lo -> cells_size sv = 104%nat ->
  ZIA sp tp sv c s m lo file g len Σ0 Σc d 0 gh st mm
    [CB 8 j0; CB 8 j8; CB 8 j16; C8 (wz (file + 136)); C8 (wz ((file + 40) ≫ 3 + 2147450880))] ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> lo + 144 <= bv_unsigned sp ->
  bv_unsigned sp < 2 ^ 63 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> bv_unsigned sp + 16 <= USTACK_TOP ->
  0 <= k < L -> L < 2 ^ 63 -> frm0 fc ->
  evt bsegs
    (fun ms => exists (mm' : mem) (t8 t16 : word), zlh sp gp tp file mm' ms
       /\ ZIA sp tp sv c s m lo file g len Σ0 Σc d 0 gh st mm' (ztc j0 t8 t16 (wz (file + 136)) file))
    (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40)) a0 (wz (L - k)) a2v a3 a4 b5 b6
             b7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz ((file + 16) ≫ 3 + 2147450880)) (wz (file + 16))
             (wz k) (wz ((file + 144) ≫ 3 + 2147450880))
             (wz ((file + 48) ≫ 3 + 2147450880)) (wz ((file + 112) ≫ 3 + 2147450880))
             (wz ((file + 136) ≫ 3 + 2147450880)) u3 u4 u5 u6)
        F (wz 0x994e0) fc None mm (seg_rom bsegs)).
Proof using Hlib lz Hlvi Hfkc Hfki lv_of fk_of AF Hzri Hzrd Hlaws client Hclkeep Hcl_errno.
  idtac "MARK-START zr_lsetup".
  intros g gh len file d k L Σ0 Σc sp gp tp sv c s st m mm lo j0 j8 j16 ra' u0 u1 u2 a0 a2v a3 a4 b5 b6 b7 u3 u4 u5 u6 F fc
         Henv0 Hsv HZ Hnz Hhi Hsep Hlo Hsp63 Hsp0 Htop Hd Hlen Hfc.
  destruct HZ as (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                  & Hok' & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hstk as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; unfold GZ_STATE_SIZE in *; lia).
  assert (HstkF : stk bsegs mm (bv_unsigned sp + -144) (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells bsegs _ _ _ FRt) as S1. cbn [cells_size csize Nat.add Z.of_nat] in S1.
    change (Z.of_nat 40) with 40 in S1. replace (bv_unsigned sp + -144 + 40) with (bv_unsigned sp + -104) in S1 by lia.
    pose proof (stk_of_rw_cells bsegs _ _ _ FRs) as S2. rewrite Hsv in S2. change (Z.of_nat 104) with 104 in S2.
    replace (bv_unsigned sp + -104 + 104) with (bv_unsigned sp) in S2 by lia.
    exact (stk_merge bsegs mm _ _ _ S1 S2 ltac:(lia)). }
  pose proof (Lpop c st mm (owned (Some gh)) sp (wz (bv_unsigned sp + -144)) tp lo s m (owned (Some g)) Henv' Henv0
                ltac:(rewrite Esp; lia) ltac:(rewrite Esp; exact HstkF)) as HenvS.
  clear HstkF.
  pose proof (Lssep _ _ _ _ _ _ _ HenvS) as Hssep.
  pose proof (keep_intro _ Henv') as Kenv'. clear Henv'.
  pose proof (keep_intro _ HenvS) as KenvS. clear HenvS.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hrel') as Krel. clear Hrel'.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (keep_intro _ Herrno) as Kerr. clear Herrno.
  pose proof (munch_refl [(bv_unsigned sp + -144, bv_unsigned sp)] mm) as MUf.
  pose proof (wmono_refl bsegs mm) as WMf.
  (* B: beqz a1 (a1 = skip - n; not taken: zeros left) *)
  zstep. brf Kb; [exfalso; try rewrite !unsigned_lit in Kb by lia; lia |].
  idtac "LS-a". showpc.
  (* and a0,s0,7; and a1,s2,7; add a0,a0,3; sd a0,8(sp); add a1,a1,3; sd a1,16(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  idtac "LS-b". showpc.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm' _) => rename mm' into m2 end.
  unfold keep in Kenv', KenvS, KART, Krel, Kenv0, Kerr.
  (* the stores were in gz_zero's own frame *)
  assert (HART2 : ART RT Σc m2).
  { apply (af_frame RT AF Σc mm m2 (bv_unsigned sp + -144) KART); [rewrite Esp0; lia| |exact WMf].
    intros a Ha. apply MUf. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. unfold USTACK_TOP in *; lia. }
  destruct (Lown c st mm m2 (owned (Some gh)) sp tp lo KenvS) as [HenvS2 Hf2].
  { eapply munch_weaken; [| exact MUf]. intros x [Hx1 _]. cbn [outside]. split; [| exact I]. lia. }
  { exact WMf. }
  { assumption. }
  pose proof (Lpush c st m2 m2 (owned (Some gh)) sp (wz (bv_unsigned sp + -144)) tp lo HenvS2 ltac:(rewrite Esp; lia)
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
  assert (Herr2 : errno_cellA m2).
  { refine (errno_munch mm m2 _ Kerr MUf WMf _).
    cbn [disjoint_from]. split; [| exact I].
    pose proof (af_sp0_range RT AF Σc mm KART) as Hr. rewrite Esp0 in Hr.
    unfold TP_A, SEGTOP_A, USTACK_TOP, STACK_WIN in *. lia. }
  apply evt_done. do 3 eexists. split.
  - do 19 eexists. split; [reflexivity| exact Hfc].
  - split; [exact Hzk|].
    split; [split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr' (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hf2 ltac:(first [lia | rewrite Esp; lia]) (fun x H => I)))|].
    split; [reflexivity|]. split; [exact FRt|]. split; [exact FRs|].
    split; [exact Efile|]. split; [exact Efd|]. split; [exact Emode'|].
    split; [exact Hrel2|]. split; [exact Hok'|]. split; [exact Hfresh'|]. split; [exact Hmsg'|]. split; [exact Houtk'|].
    split; [exact HART2|]. split; [assumption|]. split; [exact Hstk|].
    split; [exact Efr|]. split; [exact Esp0|]. split; [exact VC|]. split; [exact Hcrc| split; [exact Hlvc| split; [exact Hlkc| exact Herr2]]].
Qed.

(** gz_zero's post as a model continuation's [Q] (from the entry's runtime state [Σ0]). *)
Definition zr_Q (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (g : G) (len file : Z) : G * Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (zr_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file r s') cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - CZ + cr_back C KC phi (fst r) <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lz)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

(** A return: from a config whose machine state runs to the epilogue's post. *)
Lemma zr_ret : forall (g gh : G) (len file d r : Z) (Σ0 Σc : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m mm : mem) (lo : Z)
    (tcs : list cell) (PMc : Model -> Prop) (mo0 : Model) (Pm : machine_state -> Prop) (cf : config),
  ZIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file g len Σ0 Σc d 0 gh st mm tcs -> d <= len ->
  mat_stable PMc -> ASTA RT Σc (pin PMc mo0) Pm cf ->
  (forall ms, Pm ms -> evt bsegs (zr_post Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file
                                    (gh, r) st) ms) ->
  implMA bsegs node nstep obsF (mret (gh, r)) st
    (zr_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hlib HKC HC Hlvi Hfkc Hfki lv_of fk_of AF Hclkeep Hcl_errno.
  idtac "MARK-START zr_ret".
  intros g gh len file d r Σ0 Σc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m mm lo tcs PMc mo0 Pm cf HZ Hdl HM
         HA Hev.
  pose proof HZ as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & Eskp & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & _).
  apply (implMA_ret_evt RT AF nstep _ _ _ Σc PMc mo0 Pm _ cf HM HA Hev).
  intros c' H. destruct (asta_unpin RT Σc PMc mo0 _ c' H) as [HA' _].
  exists Σc. split; [exact (asta_true RT Σc PMc _ c' HA')|].
  split; [exact Efr|]. split; [unfold cr_back; cbn [fst]; eapply cr_less; [| exact Hcrc]; rewrite (gz_Phi_split C KC phi); unfold gz_skp;
          destruct (g_seek gh =? 0); [assert (0 <= (C + KC) * (len - d)) by (apply Z.mul_nonneg_nonneg; lia); lia
                                     | rewrite Eskp; lia]|].
  split; [exact Esp0| split; [exact (proj1 VC)| split; [lia| exact Hlkc]]].
Qed.

(** The loop (LOOP of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v): a round, gz_comp, then the next round or 0. *)
Lemma zr_loop : forall (g : G) (len file : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (j0 : list byte) (t8 t16 t24 : word),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 <= len < 2 ^ 63 ->
  x_pos (g_x g) + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_zero -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP ->
  (length (rt_frames RT Σ0) + fk_of FGz_zero <= FRAMES_MAX)%nat -> CZ <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat lz <= LIVE_MAX ->
  forall n (Σc : rts RT) (gh : G) (st : St) (mm : mem) (d : Z) (PMc : Model -> Prop) (mo0 : Model) (cf : config) ms,
  ZIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file g len Σ0 Σc d 0 gh st mm (ztc j0 t8 t16 t24 file) ->
  g_size gh <> 0 -> s_ain (g_strm gh) = 0 -> 0 <= d < len -> fdfs_only PMc -> mat_stable PMc ->
  zlh sp gp tp file mm ms -> ASTA RT Σc (pin PMc mo0) (eq ms) cf ->
  implMA bsegs node nstep obsF (gz_zero_loop gops gfuel n gh false) st
    (zr_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hlib Hcomp HKC HC Hlvi Hfkc Hfki lv_of Hnobs AF Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_c Hpcc pc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "MARK-START zr_loop".
  intros g len file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 t8 t16 t24 Henv0 Hmode Hwr Hnz Hhi
         Hsep Hlen Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Hlo144 : lo + 144 <= bv_unsigned sp) by (unfold RT_STACK in Hstk_rt; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  induction n as [|n IH]; intros Σc gh st mm d PMc mo0 cf ms HZ Hsz Hain0 Hd Hfd HM Hlh HA.
  { cbn [gz_zero_loop]. rewrite gunr_munr. apply implMA_unr. }
  destruct Hlh as (ra' & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s5v & t3 & t4 & t5 & t6 & F & fc & -> & Hfc).
  pose proof HZ as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & Eskp & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hok' & _).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  cbn [gz_zero_loop]. rewrite Eskp. cbv zeta. cbn iota. rewrite gbind_mbind.
  assert (Hk : 0 < zk_n gh (len - d) <= len - d /\ zk_n gh (len - d) <= g_size gh).
  { unfold zk_n. destruct (Z.gtb_spec (g_size gh) (len - d)); lia. }
  change (if g_size gh >? len - d then len - d else g_size gh) with (zk_n gh (len - d)).
  (eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf HM HA)).
  { intros ms <-.
    exact (zr_round g gh len file d Σ0 Σc sp gp tp _ c s st m mm lo j0 t8 t16 t24 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
             s5v t3 t4 t5 t6 F fc HZ Hsz Hain0 Hd ltac:(lia) Hpm Hnz Hhi Hsep Hlo144 Hsp63). }
  idtac "ZL1". intros ms' c' (mm2 & -> & HZ2) HA2.
  set (k := zk_n gh (len - d)) in *.
  eapply (zr_callc g (zround gh k) file len d Σ0 Σc sp gp tp _ c s st m mm2 lo
            _ 0x99550 _ _ PMc mo0 c'); [exact HZ2| lia| cbn; lia| exact Hfc| cbn; lia| exact Hsz| exact Hwr| exact Hnz
                                     | exact Hhi| exact Hlo| exact Hsp| exact Hsp0| exact Htop| exact Hfk| exact Hcr
                                     | exact Hlvr| exact Hfd| exact HM| exact HA2|].
  idtac "ZL2". intros Σ3 g3 r st1 m1 cf3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F3 fc3 HZ3 Hfc3 Hr Esz Hnf Hain3 HA3.
  cbn [g_size zround set_pos set_src set_ain] in Esz, Hnf.
  specialize (Hnf Hsz). subst r.
  (cbv beta iota zeta). (rewrite Hain3, Z.sub_0_r). (change (0 =? -1) with false). (cbv iota).
  change (set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)) with (zupd g3 k).
  idtac "ZL3". pose proof HZ3 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & Eskp3 & _) & _).
  pose proof (asta_pin RT Σ3 _ _ cf3 HA3) as HA3p.
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _ _ cf3 mat_stable_true HA3p).
  { intros ms <-.
    exact (zr_upd2 g g3 len file d k Σ0 Σ3 sp gp tp _ c s st1 m m1 lo _ (wz 0x99550) u0 u1 u2 b1 b2 b3 b4 b5 b6 b7
             u3 u4 u5 u6 F3 fc3 HZ3 Hain3 ltac:(rewrite (Esz Hsz); exact Hsz) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
             Hpm Hnz Hhi Hsep Hlo144 Hsp63). }
  idtac "ZL4". intros ms' c'' (mm3 & a0v & a2v & a3v & a4v & -> & HZ4) HA4.
  destruct (Z.eq_dec (len - d - k) 0) as [E0|N0].
  - (* all zeros in: 0 *)
    replace (g_skip (zupd g3 k) =? 0) with true by (cbn; rewrite Eskp3; symmetry; apply Z.eqb_eq; lia).
    rewrite gret_mret.
    eapply (zr_ret g (zupd g3 k) len file (d + k) 0 Σ0 Σ3); [exact HZ4| lia| exact mat_stable_true| exact HA4|].
    intros ms <-.
    idtac "ZL5". replace (len - d - k) with 0 by lia.
    (* B: bnez a1 (a1 = 0: not taken); j 0x9965c *)
    zstep. idtac "ZL5a". showpc.
    first [if_lit | (try rewrite bv_eqb_refl; cbn [negb])]. showpc.
    zstep. idtac "ZL5b". showpc.
    eapply (zr_exit g (zupd g3 k) len file (d + k) 0 Σ0 Σ3); [exact Henv0| exact Hmode| exact HZ4| exact Hfc3| lia
                                                  | left; reflexivity| intros _; lia| cbn; exact Hain3| intros _; reflexivity
                                                  | exact Hlo144| exact Hsp63| exact Hnz| exact Hhi].
  - (* the next round *)
    replace (g_skip (zupd g3 k) =? 0) with false by (cbn; rewrite Eskp3; symmetry; apply Z.eqb_neq; lia).
    cbv iota.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
              (zlh sp gp tp file mm3) c'' mat_stable_true HA4).
    + intros ms <-.
      idtac "ZL6a". zstep. showpc. brf Kb; [| exfalso; try rewrite !unsigned_lit in Kb by lia; lia].
      idtac "ZL6b". apply evt_done. do 19 eexists. split; [reflexivity| exact Hfc3].
    + idtac "ZL6". intros ms'' c3 Hlh' HA'.
      eapply (IH Σ3 (zupd g3 k) st1 mm3 (d + k) (fun _ => True) (cfg_model cf3) c3 ms'');
        [exact HZ4| cbn; rewrite (Esz Hsz); exact Hsz| cbn; exact Hain3| lia| exact fdfs_only_true| exact mat_stable_true
        | exact Hlh'| exact HA'].
Qed.

(** The first round (FIRST of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v), at 0x897d0 with nothing pending: [len] zero, or memset the start of
    [in], the round, gz_comp, then 0 or the loop. *)
Lemma zr_first : forall (g : G) (len file : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (j0 j8 j16 j24 : list byte),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 < len < 2 ^ 63 ->
  x_pos (g_x g) + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_zero -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP ->
  (length (rt_frames RT Σ0) + fk_of FGz_zero <= FRAMES_MAX)%nat -> CZ <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat lz <= LIVE_MAX ->
  forall n (Σc : rts RT) (gh : G) (st : St) (mm : mem) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
         (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4 x5 x6 x9 x10 x11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ZIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file g len Σ0 Σc 0 0 gh st mm
    (ztc0 j0 j8 j16 j24 file) ->
  frm0 fc -> g_size gh <> 0 -> s_ain (g_strm gh) = 0 -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz (file + 144)) x3 x4 (wz 2147450880) x6 x5 (wz ((file + 144) ≫ 3 + 2147450880)) x10 x9 x11
                 t3 t4 t5 t6)
            F (wz 0x993d0) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (gz_zero_loop gops gfuel n gh true) st
    (zr_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hlib Hmemset Hcomp Hphi HKC HC Hlvi Hfkc Hfki lv_of Hnobs AF Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_m Hstk_c Hpcm Hpcc cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "MARK-START zr_first".
  intros g len file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 Henv0 Hmode Hwr Hnz
         Hhi Hsep Hlen Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr n Σc gh st mm PMc mo0 cf ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         x3 x4 x5 x6 x9 x10 x11 t3 t4 t5 t6 F fc HZ Hfc Hsz Hain0 Hfd HM HA.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Hlo144 : lo + 144 <= bv_unsigned sp) by (unfold RT_STACK in Hstk_rt; lia).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144)
    by (apply unsigned_lit; unfold GZ_STATE_SIZE in Hsep; lia).
  destruct n as [|n]; [cbn [gz_zero_loop]; rewrite gunr_munr; apply implMA_unr|].
  cbn [gz_zero_loop].
  pose proof HZ as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & Eskp0 & _) & _).
  rewrite Eskp0. replace (len - 0) with len by lia. cbv zeta. cbn iota. rewrite gbind_mbind.
  pose proof HZ as (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc & Herrno).
  pose proof Hok' as Hok''. gz_ok_parts Hok''.
  pose proof Hrel' as Hrel''.
  destruct Hrel'' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (F1 & _). destruct (F1 Hsz) as (pin & Epin & Einp).
  assert (Hdl : zlen (b_data (g_in gh)) = 2 * g_size gh) by (rewrite (Hinlen Hsz), Emode'; reflexivity).
  assert (Hk : 0 < zk_n gh len <= len /\ zk_n gh len <= g_size gh).
  { unfold zk_n. destruct (Z.gtb_spec (g_size gh) len); lia. }
  set (k := zk_n gh len) in *.
  change (if g_size gh >? len then len else g_size gh) with k.
  (* in's first k bytes, for memset *)
  pose proof Hmem as Hm. destruct Hm as (Hinm & _). specialize (Hinm Hsz).
  rewrite <- (firstn_skipn (Z.to_nat k) (b_data (g_in gh))) in Hinm.
  unfold gz_bytes in Hinm. rewrite map_app in Hinm. apply u8arr_appA in Hinm. destruct Hinm as [HinA _].
  assert (EkA : Z.of_nat (length (map (Z_to_bv 8) (firstn (Z.to_nat k) (b_data (g_in gh))))) = k)
    by (rewrite length_map, length_firstn; unfold zlen in Hdl; lia).
  set (bsA := map (Z_to_bv 8) (firstn (Z.to_nat k) (b_data (g_in gh)))) in *.
  assert (Eowngh : owned (Some gh)
                   = [(g_self gh, GZ_STATE_SIZE)] ++ (pin, zlen (b_data (g_in gh))) :: zf_rest dblocks iblocks gh).
  { change (owned (Some gh)) with ((g_self gh, GZ_STATE_SIZE) :: gz_owned dblocks iblocks gh).
    rewrite (zf_owned_split _ _ gh pin Hsz Epin). reflexivity. }
  assert (Hinlive : In (addr pin, zlen (b_data (g_in gh))) (rt_live RT Σc)).
  { pose proof Hlive as L. rewrite Eowngh in L. exact (Forall_inv (Forall_inv_tail L)). }
  pose proof (af_acc_live RT AF Σc mm _ _ HART Hinlive) as (_ & HaccIn).
  pose proof (af_live_range RT AF Σc mm _ _ HART Hinlive) as (Hinp0 & Hinpe & _).
  pose proof Hstk as (Hlo0 & _ & _).
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _ _ cf HM HA).
  { intros ms <-.
    idtac "ZF-1".
    exact (zr_f1 g gh len file Σ0 Σc sp gp tp _ c s st m mm lo j0 j8 j16 j24 ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x3 x4
             x5 x6 x9 x10 x11 t3 t4 t5 t6 F fc HZ Hsz ltac:(lia) Hnz Hhi Hsep Hlo144 Hsp63). }
  intros ms' c' (q & Eq & ->) HA1.
  rewrite Epin in Eq. injection Eq as Eq. subst q.
  (* memset(in, 0, n): a pure callee, through __asan_memset *)
  pose proof (Hmemset [(g_self gh, GZ_STATE_SIZE)] (zf_rest dblocks iblocks gh) pin (zlen (b_data (g_in gh))) k 0
                bsA ltac:(lia) ltac:(lia) EkA) as HMs.
  unfold call_contract_A in HMs. rewrite Hpcm in HMs.
  eapply (implMA_pure_seq nstep Hnobs tt st).
  { apply (HMs (wz 0x99428) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) (wz (addr pin))
               (wz 0) (wz k) a3 a4 a5 a6 a7 (wz (file + 144)) (wz (file + 48)) (wz (file + 112)) (wz 2147450880) x6
               (wz k) (wz ((file + 144) ≫ 3 + 2147450880)) (wz ((file + 48) ≫ 3 + 2147450880))
               (wz ((file + 112) ≫ 3 + 2147450880)) x11 t3 t4 t5 t6
               F fc mm c st lo Σc (WalkB.pin PMc mo0) c').
    - rewrite <- Eowngh. split; [exact Henv'| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [lia|]. split; [rewrite Hdl; lia|]. rewrite <- Einp. exact HinA.
    - cbv beta. constructor; [| constructor]. cbv beta iota. intros Hn. split.
      + intros i Hi. apply HaccIn. lia.
      + left. exists (addr pin), (zlen (b_data (g_in gh))). split; [exact Hinlive| lia].
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -144) with (bv_unsigned sp + (-9) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc.
    - exact (pin_fdfs_only PMc mo0 Hfd).
    - exact (pin_mat_stable PMc mo0 HM).
    - exact HART.
    - split; [rewrite Esp; exact Hstk|]. split; [rewrite Esp0; exact Hsp0|].
      split; [rewrite Esp; unfold RT_STACK in *; lia|]. split; [rewrite Esp; lia|].
      rewrite Esp. replace (bv_unsigned sp + -144) with (bv_unsigned sp + (-9) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - destruct VC as [Ev Hc0]. rewrite Esp, (rt_ceil_vsh RT Σ0 Σc Ev). lia.
    - rewrite Efr. lia.
    - eapply cr_rt; [| | exact Hcrc]; [| lia].
      assert (0 <= PhiN gh).
      { unfold gz_PhiN. pose proof (gz_ind_range gh).
        first [pose proof (gz_phi_nonneg phi Hphi gh) | pose proof (gz_phi_nonneg C KC phi Hphi gh)].
        rewrite Hain0. nia. }
      assert (0 <= (C + KC) * (len - 0 - 0)) by (apply Z.mul_nonneg_nonneg; lia). lia.
    - lia.
    - exact HA1. }
  intros c2 (Σ1 & HA2 & Hfr1' & Hcr1' & Hsp01' & Hvsh1' & Hlv1' & Hlk1').
  (* memset's return to gz_comp's entry *)
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model c2) _
            (zf2_post g gh len file Σ0 Σ1 sp gp tp _ c s st m lo j0 j8 j16 x6) c2 mat_stable_true
            (asta_pin RT Σ1 _ _ c2 HA2)).
  { intros ms (Hpost & Haft).
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FF1 & fc1 & m1 &
                       -> & Hfc1 & (Henv1 & _ & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hkp1 & (Ea0 & Hzero)).
    destruct Haft as (HART1 & Hmi1 & Hstk1). rewrite Esp in Hstk1. cbn [ms_mem] in HART1, Hmi1, Hstk1.
    rewrite <- Eowngh in Henv1, Hlive1, Hbd1.
    exact (zr_f2 g gh len file Σ0 Σc Σ1 sp gp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s st m mm m1 lo j0 j8 j16 j24 pin u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7
             x6 x11 u3 u4 u5 u6 FF1 fc1 Henv0 eq_refl HZ Hsz Hain0 ltac:(lia) Hpm Hnz Hhi Hsep Hlo144 Hsp63 Hsp0 Htop Epin
             Henv1 Hlive1 Hcl1 Hcf1 Hbd1 Hfr1 Hkp1 Hzero HART1 Hmi1 Hstk1 Hfr1' Hsp01' Hvsh1' ltac:(lia) ltac:(lia)
             ltac:(cbv beta in Hlk1'; rewrite <- Eowngh in Hlk1'; exact Hlk1') Hfc1). }
  idtac "ZF-2".
  intros ms3 c3 (m2 & u0 & u1 & u2 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & -> & Hfc2 & HZ2) HA3.
  eapply (zr_callc g (zround (set_inb (lput (b_data (g_in gh)) 0 (zrep k 0)) gh) k) file len 0 Σ0 Σ1 sp gp tp _ c s st m
            m2 lo _ 0x99464 _ _ (fun _ => True) (cfg_model c2) c3);
    [exact HZ2| lia| cbn; lia| exact Hfc2| cbn; lia| exact Hsz| exact Hwr| exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hsp0
    | exact Htop
    | exact Hfk| exact Hcr| exact Hlvr| exact fdfs_only_true| exact mat_stable_true| exact HA3|].
  idtac "ZF-3".
  intros Σ3 g3 r st1 m3 cf3 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F3 fc3 HZ3 Hfc3 Hr Esz Hnf Hain3 HA4.
  cbn [g_size zround set_pos set_src set_ain set_inb] in Esz, Hnf.
  specialize (Hnf Hsz). subst r.
  (cbv beta iota zeta). (rewrite Hain3, Z.sub_0_r). change (0 =? -1) with false. cbv iota.
  change (set_skip14 (g_skip g3 - k) (set_pos (x_pos (g_x g3) + k) g3)) with (zupd g3 k).
  pose proof HZ3 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & Eskp3 & _) & _).
  pose proof (asta_pin RT Σ3 _ _ cf3 HA4) as HA4p.
  idtac "ZF-4".
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _ _ cf3 mat_stable_true HA4p).
  { intros ms <-.
    eapply (zr_upd1 g g3 len file 0 k Σ0 Σ3 sp gp tp _ c s st1 m m3 lo _ (wz 0x99464) v0 v1 v2 e1 e2 e3 e4 e5 e6 e7
             v3 v4 v5 v6 _ _ F3 fc3 HZ3 Hain3 ltac:(rewrite (Esz Hsz); exact Hsz) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
             Hpm Hnz Hhi Hsep Hlo144 Hsp63). }
  idtac "ZF-5".
  intros ms' c'' (mm3 & a0v & a2v & a3v & a4v & -> & HZ4) HA5.
  destruct (Z.eq_dec (len - k) 0) as [E1|N1].
  - (* all zeros in: 0 *)
    replace (g_skip (zupd g3 k) =? 0) with true by (cbn; rewrite Eskp3; symmetry; apply Z.eqb_eq; lia).
    rewrite gret_mret.
    eapply (zr_ret g (zupd g3 k) len file (0 + k) 0 Σ0 Σ3); [exact HZ4| lia| exact mat_stable_true| exact HA5|].
    intros ms <-.
    replace (len - 0 - k) with 0 by lia.
    idtac "ZF-6".
    (* B: beqz a1 (a1 = 0: taken, to the epilogue at 0x9965c) *)
    zstep. showpc.
    first [if_lit | (try rewrite bv_eqb_refl; cbn [negb])]. showpc.
    eapply (zr_exit g (zupd g3 k) len file (0 + k) 0 Σ0 Σ3); [exact Henv0| exact Hmode| exact HZ4| exact Hfc3| lia
                                                  | left; reflexivity| intros _; lia| cbn; exact Hain3| intros _; reflexivity
                                                  | exact Hlo144| exact Hsp63| exact Hnz| exact Hhi].
  - (* the loop *)
    replace (g_skip (zupd g3 k) =? 0) with false by (cbn; rewrite Eskp3; symmetry; apply Z.eqb_neq; lia).
    cbv iota.
    idtac "ZF-7".
    destruct n as [|n']; [cbn [gz_zero_loop]; rewrite gunr_munr; apply implMA_unr|].
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _ _ c'' mat_stable_true HA5).
    { intros ms <-.
      eapply (zr_lsetup g (zupd g3 k) len file (0 + k) k (len - 0) Σ0 Σ3 sp gp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
               c s st1 m mm3 lo j0 j8 j16 (wz 0x99464) v0 v1 v2 a0v a2v a3v a4v e5 e6 e7 v3 v4 v5 v6 F3 fc3 Henv0 eq_refl HZ4
               Hnz Hhi Hsep Hlo144 Hsp63 Hsp0 Htop ltac:(lia) ltac:(lia) Hfc3). }
    idtac "ZF-8".
    intros ms4 c4 (m4 & t8 & t16 & Hlh & HZ5) HA6.
    eapply (zr_loop g len file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 t8 t16 (wz (file + 136))
              Henv0 Hmode Hwr Hnz Hhi Hsep ltac:(lia) Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr (S n') Σ3 (zupd g3 k) st1 m4 (0 + k)
              (fun _ => True) (cfg_model cf3) c4 ms4);
      [exact HZ5| cbn; rewrite (Esz Hsz); exact Hsz| cbn; exact Hain3| lia| exact fdfs_only_true| exact mat_stable_true
      | exact Hlh| exact HA6].
  Unshelve. all: try exact (wz 0).
Qed.

(** At 0x897a0, the buffers allocated (AINT of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzP/GzZero.v): the pending input compressed first, if any, then the
    first round. *)
Lemma zr_aint : forall (g : G) (len file : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (j0 j8 j16 j24 : list byte),
  env c s m (owned (Some g)) sp tp lo -> g_mode g = GZ_WRITE -> wr_ok s (g_fd g) ->
  0 < file -> file + GZ_STATE_SIZE < 2 ^ 63 -> file + GZ_STATE_SIZE <= lo -> 0 < len < 2 ^ 63 ->
  x_pos (g_x g) + len <= POS_MAX ->
  lo <= bv_unsigned sp - stack_of FGz_zero -> bv_unsigned sp mod 16 = 0 -> rt_sp0 RT Σ0 - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP ->
  (length (rt_frames RT Σ0) + fk_of FGz_zero <= FRAMES_MAX)%nat -> CZ <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat lz <= LIVE_MAX ->
  forall (Σc : rts RT) (gh : G) (st : St) (mm : mem) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
         (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 t3 t4 t5 t6 : word) (F : bvmap 5 word)
         (fc : bv 32),
  ZIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file g len Σ0 Σc 0 0 gh st mm
    (ztc0 j0 j8 j16 j24 file) ->
  frm0 fc -> g_size gh <> 0 -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σc (pin PMc mo0)
    (eq (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) a0 a1 a2 a3 a4 a5 a6 a7
                 x2 x3 x4 (wz 2147450880) x6 x5 x7 x9 x8 x10 t3 t4 t5 t6)
            F (wz 0x993a0) fc None mm (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF
    (gbind gops (if negb (s_ain (g_strm gh) =? 0) then gz_comp gops gfuel gh Z_NO_FLUSH else gret gops (gh, 0))
       (fun x => match x with
                 | (g1, r1) => if r1 =? -1 then gret gops (g1, -1) else gz_zero_loop gops gfuel gfuel g1 true
                 end)) st
    (zr_Q Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf.
Proof using Hlib Hmemset Hcomp Hphi HKC HC Hlvi Hfkc Hfki lv_of Hnobs AF Hzri Hzrd Hwr_frame Hlaws client Hstk_rt Hstk_m Hstk_c Hpcm Hpcc cstack_of cpc_of pc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "MARK-START zr_aint".
  intros g len file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 Henv0 Hmode Hwr Hnz
         Hhi Hsep Hlen Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr Σc gh st mm PMc mo0 cf ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2
         x3 x4 x5 x6 x7 x8 x9 x10 t3 t4 t5 t6 F fc HZ Hfc Hsz Hfd HM HA.
  pose proof HZ as (Hzk & (Henv' & Htp & Hlive & Hcl & Hcf & Hbd) & Hfr' & Htcs & FRt & FRs & Efile & Efd & Emode' & Hrel'
                    & Hok' & Hfresh' & Hmsg' & Houtk' & HART & Hmi & Hstk & Efr & Esp0 & VC & Hcrc & Hlvc & Hlkc).
  pose proof Hzk as (Edir & Ep & Eu & Hsr & Hrr & Esk & Esk0 & Esrc & Ewant & Eskp & Elen).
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
  assert (Hlo144 : lo + 144 <= bv_unsigned sp) by (unfold RT_STACK in Hstk_rt; lia).
  destruct (Z.eq_dec (s_ain (g_strm gh)) 0) as [Ea0|Na0].
  - (* nothing pending: on to the first round *)
    rewrite Ea0. change (negb (0 =? 0)) with false. cbv iota.
    rewrite gbind_mbind, gret_mret. apply implMA_mret_bind. cbv beta iota. change (0 =? -1) with false. cbv iota.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (eq (MS (mkR ra' (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) (wz 0) a1 a2 a3
                           a4 a5 a6 a7 (wz (file + 144)) x3 x4 (wz 2147450880) x6 x5 (wz ((file + 144) ≫ 3 + 2147450880))
                           x9 x8 x10 t3 t4 t5 t6)
                      F (wz 0x993d0) fc None mm (seg_rom bsegs))) cf HM HA).
    { intros ms <-.
      zstep. zstep. try rewrite (Z.mod_small (file + 144) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. rewrite sx32_wz by lia. rewrite Ea0. zstep. first [if_lit | br K2].
      apply evt_done. reflexivity. }
    intros ms' c' <- HA1.
    exact (zr_first g len file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 Henv0 Hmode
             Hwr Hnz Hhi Hsep Hlen Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr gfuel Σc gh st mm PMc mo0 c' ra' t0 t1 t2 (wz 0) a1
             a2 a3 a4 a5 a6 a7 x3 x4 x5 x6 x8 x9 x10 t3 t4 t5 t6 F fc HZ Hfc Hsz Ea0 Hfd HM HA1).
  - (* gz_comp(state, Z_NO_FLUSH) first *)
    rewrite (proj2 (Z.eqb_neq _ 0) Na0). change (negb false) with true. cbv iota. rewrite gbind_mbind.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σc PMc mo0 _
              (eq (entry_st (wz 0x993c8) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40))
                     (wz file) (wz 0) a2 a3 a4 a5 a6 a7 (wz (file + 144)) x3 x4 (wz 2147450880) x6 x5
                     (wz ((file + 144) ≫ 3 + 2147450880)) x9 x8 x10 t3 t4 t5 t6 F fc 0x9a984 mm)) cf HM HA).
    { intros ms <-.
      zstep. zstep. try rewrite (Z.mod_small (file + 144) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
      zstep. zstep. zstep. first [if_lit | br K1].
      zstep. rewrite sx32_wz by lia. zstep. br K2.
      zstep. zstep. zstep.
      apply evt_done. reflexivity. }
    intros ms' c' <- HA1.
    eapply (zr_callcE g gh file len 0 0 Σ0 Σc sp gp tp _ c s st m mm lo _ 0x993c8 _ _ PMc mo0 c');
      [exact HZ| lia| exact Hfc| lia| exact Hsz| exact Hwr| exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hsp0
      | exact Htop
      | exact Hfk| exact Hcr| exact Hlvr| exact Hfd| exact HM| exact HA1|].
    intros Σ3 g3 r st1 m1 cf3 v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 F3 fc3 HZ3 Hfc3 Hr Esz Hnf Hain3 HA4.
    specialize (Hnf Hsz). subst r.
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    pose proof (asta_pin RT Σ3 _ _ cf3 HA4) as HA4p.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
              (eq (MS (mkR (wz 0x993c8) (wz (bv_unsigned sp + -144)) gp tp v0 v1 v2 (wz file) (wz (file + 40)) (wz 0)
                           (wz (-1)) e2 e3 e4 e5 e6 e7 (wz (file + 144)) x3 x4 (wz 2147450880) x6 x5
                           (wz ((file + 144) ≫ 3 + 2147450880)) x9 x8 x10 v3 v4 v5 v6)
                      F3 (wz 0x993d0) fc3 None m1 (seg_rom bsegs))) cf3 mat_stable_true HA4p).
    { intros ms <-.
      replace (ret_pc (wz 0x993c8)) with (wz 0x993c8) by (apply bv_eq; vm_compute; reflexivity).
      rewrite gzw_wz.
      zstep. zstep. first [if_lit | br Kr].
      apply evt_done. reflexivity. }
    intros ms' c'' <- HA5.
    exact (zr_first g len file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 Henv0 Hmode
             Hwr Hnz Hhi Hsep Hlen Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr gfuel Σ3 g3 st1 m1 (fun _ => True) (cfg_model cf3)
             c'' (wz 0x993c8) v0 v1 v2 (wz 0) (wz (-1)) e2 e3 e4 e5 e6 e7 x3 x4 x5 x6 x8 x9 x10 v3 v4 v5 v6 F3 fc3 HZ3 Hfc3
             ltac:(rewrite (Esz Hsz); exact Hsz) Hain3 fdfs_only_true mat_stable_true HA5).
Qed.

Lemma zr_pro : forall (g : G) (file len : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  0 <= len < 2 ^ 63 -> len = g_skip g -> errno_cellA m -> g_mode g = GZ_WRITE -> src_ok g -> room_ok g -> fresh_ok g -> msg_ok g -> out_ok g ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  gzf s m file (Some g) ->
  lo <= bv_unsigned sp - stack_of FGz_zero -> bv_unsigned sp mod 16 = 0 ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ -> PhiN g + (C + KC) * len <= CZ ->
  evt bsegs
    (fun ms => exists (m0 : mem) (j0 j8 j16 j24 : list byte) (x0 x1 : word),
       ms = MS (mkR ra (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) x0 x1 a2 a3 a4 a5
                    a6 a7 s2 s3 s4 (wz 2147450880) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz 0x99388) fc None m0 (seg_rom bsegs)
       /\ ZIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file g len Σ Σ 0 0 g s m0
            (ztc0 j0 j8 j16 j24 file))
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz file) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc 0x99320 m).
Proof using Hlib lz Hlvi Hfkc Hfki lv_of fk_of AF Hzri Hzrd Hlaws Halign client Hstk_rt Hclkeep Hcl_errno.
  idtac "MARK-START zr_pro".
  intros g file len ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s
         lo Σ Hlen Elen Herr Hmode Hsrc Hrm Hfresh Hmsgok Houtok (Henv & Htp & Hlive & Hcl & Hcf & Hbd) Hf Hlo Hsp HART Hcall
         Hceil Hpot.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  cbn in Hfile.
  unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Hrel) as Krel. clear Hrel.
  pose proof (keep_intro _ Henv) as Kenv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -144, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 104%nat Hst.
  rename FR into FRs.
  apply (rw_cells_split_CB bsegs _ _ [] 104 junk [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRs; [| reflexivity].
  cbn [mk_CB_cells app] in FRs.
  carve_frame 40%nat Hst.
  rename FR into FRt.
  apply (rw_cells_split_CB bsegs _ _ [] 40 junk0 [] [8; 8; 8; 8; 8]%nat) in FRt; [| reflexivity].
  cbn [mk_CB_cells app] in FRt.
  (* add sp,sp,-144; the 13 saves *)
  do 14 zstep.
  unfold keep in Kf, Krel, Kenv, KART.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m0 end).
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -144) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. unfold USTACK_TOP in *; lia. }
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  clear HART0.
  pose proof (keep_intro _ KART) as KART'. clear KART.
  (* B: mv s0,a0; and a0,a0,7; bnez a0 (UBSan: the handle alignment, the trap arm closed by UTrap); then auipc a0;
     ld a0,..(a0); ld s5,0(a0); add s1,s0,40; srl a0,s1,3; add a0,a0,s5; sd a0,32(sp)
     (A: auipc a1; ld a1; ld s7,0(a1); mv s1,a0; add s0,a0,40; srl a0,s0,3; add a0,a0,s7; sd a0,32(sp)) *)
  zstep.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal16. rewrite <- Hfile in Hal16.
  zstep. zstep. brf Kal; [utrap_close Kal | ].
  zstep. zstep. zstep. zstep. zstep.
  try rewrite (Z.mod_small (file + 40) 18446744073709551616) by (unfold GZ_STATE_SIZE in Hhi; lia).
  zstep. zstep.
  try (lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end).
  unfold keep in KART'.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -144) KART'); [lia| |exact WM].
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
  zstep. try rewrite sxb0A. zstep.
  first [if_lit | br K0 | (rewrite bv_eqb_refl; cbn [negb]; try (change (if false then wz 628320 else wz 627592) with (wz 627592)))].
  (* the world at sp - 144 *)
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 (owned (Some g)) sp (wz (bv_unsigned sp + -144)) tp lo Kenv ltac:(rewrite Esp; lia) MUo
                WM ltac:(assumption)) as Henv1.
  destruct (Lown c s m m1 (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [_ Hfr1].
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 file g Kf Hsrc Hk1)
    as Hf1.
  destruct Hf1 as [[_ Hrel1] _].
  apply evt_done. do 7 eexists. split; [reflexivity|].
  split.
  { split; [reflexivity|]. split; [lia|]. split; [unfold gz_used; destruct (g_seek g =? 0); lia|]. split; [exact Hsrc|]. split; [exact Hrm|]. split; [intros _; reflexivity|]. split; [intros E; left; exact E|].
    split; [intros H; exact H|]. split; [intros H; exact H|]. split; [lia| exact Elen]. }
  split; [split; [exact Henv1| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]|].
  split; [exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun x H => I))|]. split; [reflexivity|]. split; [exact FRt|]. split; [exact FRs|].
  split; [exact Hfile|]. split; [reflexivity|]. split; [exact Hmode|].
  split; [exact Hrel1|]. split; [exact Hgok|]. split; [exact Hfresh|]. split; [exact Hmsgok|]. split; [exact Houtok|].
  split; [exact HART1|]. split; [assumption|]. split; [exact Hst|].
  split; [reflexivity|]. split; [reflexivity|]. split; [split; [reflexivity| exact Hceil]|].
  split; [rewrite Z.sub_0_r; lia|].
  split; [lia| split; [exact (live_keep_refl _ _ _)|]].
  refine (errno_munch m m1 _ Herr MU WM _).
  pose proof (af_sp0_range RT AF Σ m KART') as Hr.
  cbn [disjoint_from]. unfold TP_A, SEGTOP_A, USTACK_TOP, STACK_WIN in *. split; [lia| exact I].
Qed.

(** gz_zero at the walk's budget, gz_init's part of it taken only when nothing is allocated yet; it gives back its
    result's potential. *)
Lemma gz_zero_walkA : forall (g : G) (file : Z),
  0 < g_skip g < 2 ^ 63 -> g_mode g = GZ_WRITE -> x_pos (g_x g) + g_skip g <= POS_MAX -> fresh_ok g -> msg_ok g ->
  out_ok g -> src_ok g -> room_ok g ->
  (g_size g = 0 -> cr_of FGz_init <= ci /\ (lv_of FGz_init <= li)%nat) -> cr_zeroa C KC phi PHI0 ci g <= CZ ->
  call_contract_Ar addr env frame cl_live cl_frames RT nstep (pc_of FGz_zero) (stack_of FGz_zero) (fk_of FGz_zero) CZ
    (fun r => cr_back C KC phi (fst r)) lz
    (owned (Some g)) (gz_zero gops gfuel g) ERRNO_IV [] (fun r => owned (Some (fst r)))
    (fun c s m _ a0 _ _ _ _ _ _ _ => at_file (Some g) file s m a0 /\ wr_ok s (g_fd g) /\ errno_cellA m)
    (fun _ _ _ _ => []) (zr_R g file).
Proof using Hlib Hcib Hinit Hmemset Hcomp HPHI0 Hphi HKC HC Hlvi Hfkc Hfki Hnobs AF Hzri Hzrd Hwr_frame Hlaws Halign client Hstk_rt Hstk_m Hstk_c Hstk_i Hpcm Hpcc Hpci Hpc cstack_of cpc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "MARK-START gz_zero_walkA".
  unfold call_contract_Ar.
  intros g file Hsk Hmode Hpm Hfresh Hmsgok Houtok Hsrc Hrm Hbud HCZ.
  unfold cr_zeroa, cr_zero in HCZ.
  remember (g_skip g) as len eqn:Elen0.
  assert (Hlen : 0 <= len < 2 ^ 63) by lia.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hwr & Herr) HBs Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hat as [Hf Ha0]. subst a0.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. cbn in Hfile.
  pose proof Hgok as Hgo. gz_ok_parts Hgo.
  pose proof (gz_Phi_nonneg C KC phi HC HKC Hphi g ltac:(lia) ltac:(lia)) as Hpotn.
  assert (Hlen0 : 0 <= (C + KC) * len) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hpot0 : PhiN g + (C + KC) * len <= CZ).
  { pose proof (cr_alloc_nonneg C PHI0 HC HPHI0 ci g Hcib). lia. }
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  assert (Hin : In (file, GZ_STATE_SIZE) (rt_live RT Σ)) by (rewrite Hfile; inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART Hin) as (_ & Hfb & _).
  assert (Hsep : file + GZ_STATE_SIZE <= lo) by lia.
  assert (Hlo144 : lo + 144 <= bv_unsigned sp) by lia.
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Esp : bv_unsigned (wz (bv_unsigned sp + -144)) = bv_unsigned sp + -144) by (apply unsigned_lit; lia).
  change (implMA bsegs node nstep obsF (gz_zero gops gfuel g) s
            (zr_Q Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo g len file) cf).
  eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _ _ cf Hms HAp).
  { intros ms <-.
    exact (zr_pro g file len ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
             fc m c s lo Σ ltac:(lia) Elen0 Herr Hmode Hsrc Hrm Hfresh Hmsgok Houtok Henv Hf Hlo Hsp HART Hcall Hceil Hpot0). }
  intros ms' c' (m0 & j0 & j8 & j16 & j24 & x0 & x1 & -> & HZ0) HA0.
  pose proof HZ0 as (_ & _ & Hfr0 & _ & FRt0 & FRs0 & _ & _ & _ & Hrel0 & _).
  pose proof Hrel0 as Hrel0'.
  destruct Hrel0' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 &
                      pad1 & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  unfold gz_zero.
  destruct (Z.eq_dec (g_size g) 0) as [Es0|Ns0].
  - (* nothing allocated yet: gz_init, then on at 0x897a0 (or -1) *)
    rewrite (proj2 (Z.eqb_eq (g_size g) 0) Es0). rewrite gbind_mbind.
    destruct (proj1 Hfresh Es0) as (Hain0 & Hz0).
    assert (Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None) by (intros Hd; exact (proj1 (proj2 Hfresh Hd))).
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
              (eq (entry_st (wz 0x99398) (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40))
                     (wz file) x1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz 2147450880) s6 s7 s8 s9 s10 s11 t3 t4 t5
                     t6 F fc 0x9a0a4 m0)) c' Hms HA0).
    { intros ms <-.
      zstep. rewrite sx32_wz by lia. rewrite Es0. zstep. first [if_lit | br K1].
      zstep. zstep.
      apply evt_done. reflexivity. }
    intros ms1 c1 <- HA1.
    destruct (Hbud Es0) as [Bci Bli].
    (* gz_init's part of the budget: its credit and the fresh state's potential *)
    unfold cr_alloc in HCZ. rewrite (proj2 (Z.eqb_eq (g_size g) 0) Es0) in HCZ. cbv iota in HCZ.
    assert (Hci0 : ci <= CZ).
    { assert (0 <= C * PHI0) by (apply Z.mul_nonneg_nonneg; lia).
      assert (PhiN g = 0) by (unfold gz_PhiN, gz_ind, gz_phi; rewrite Hain0, Hz0; cbn; ring). lia. }
    pose proof (Hinit g file Es0 Hmode Hain0 Hz0 Hout0 Hmsgok) as HI. unfold gz_contract_A in HI. rewrite Hpci in HI.
    pose proof HZ0 as (_ & HenvA0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HART0 & _ & Hstk0 & _).
    eapply implMA_callA_path.
    + exact HI.
    + exact HenvA0.
    + split; [| reflexivity]. split; [split; [exact Hfile| rewrite Hfile; rewrite Hfile in Hrel0; exact Hrel0]|].
      intros g0 Eg0. inversion Eg0; subst g0. split; [exact Hgok| split; [exact Hnz| exact Hhi]].
    + constructor.
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -144) with (bv_unsigned sp + (-9) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART0.
    + split; [rewrite Esp; exact Hstk0|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -144) with (bv_unsigned sp + (-9) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp. lia.
    + lia.
    + lia.
    + lia.
    + exact HA1.
    + intros [g0 r0] st0 cf2 [Hgpath (Σ1 & HA2 & Hfr1' & Hcr1' & Hsp01' & Hvsh1' & Hlv1' & Hlk1')].
      destruct (asta_eq RT Σ1 _ _ cf2 HA2) as (ms2 & (Hpost & Haft) & HA2e).
      destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 &
                         -> & Hfc1 & (Henv1 & _ & Hlive1 & Hcl1 & Hcf1 & Hbd1) & Hfr1 & Hkp1 & HR1).
      destruct Haft as (HART1 & Hmi1 & Hstk1). rewrite Esp in Hstk1. cbn [ms_mem fst snd] in *.
      destruct HR1 as ([[Ea0 Hgzf1] [Hfresh1 [Hmsg1 Houtk1]]] & Hr0 & Efd0 & Emode0 & Eain0 & Epos0 & Eseek0 & Eskip0
                       & Esrc0 & Edir0 & Ephi0).
      subst b0.
      replace (ret_pc (wz 0x99398)) with (wz 0x99398) by (apply bv_eq; vm_compute; reflexivity).
      pose proof Hgzf1 as [[Hfile1 Hrel1'] Hok1]. destruct (Hok1 g0 eq_refl) as [Hgok1 _].
      assert (Hzi1 : ZIA sp tp (zsv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) c s m lo file g len Σ Σ1 0 0 g0 st0 m1
                       (ztc0 j0 j8 j16 j24 file)).
      { split.
        { split; [exact Edir0|]. split; [lia|]. split; [unfold gz_used; rewrite Epos0, Eseek0, Eskip0; destruct (g_seek g =? 0); lia|].
          split; [intros Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
          split; [intros _ Ha; exfalso; apply Ha; rewrite Eain0; exact Hain0|].
          split; [intros E; exfalso; exact (E Es0)|]. split; [intros _; destruct Hr0 as [[_ H8]|[_ Hk]]; [right; exact H8| left; rewrite Hk; exact Es0]|].
          split; [intros [o Eo]; exists o; rewrite Esrc0; exact Eo|].
          split; [intros _; destruct Hr0 as [[Er0 _]|[_ Hk0]];
                 [destruct Hgpath as (mo' & tr' & mo1' & Hp'); exact (gz_init_want _ _ _ _ _ _ _ _ Hp' Er0)
                 | left; rewrite Hk0; exact Es0]|].
          split; [rewrite Eskip0; lia| exact Elen0]. }
        split; [split; [exact Henv1| split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr0 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr1 ltac:(rewrite Esp; lia)
                                                   (fun x H => I)))|].
        split; [reflexivity|].
        split; [apply (rw_cells_agree bsegs m0 m1 _ _ FRt0); intros x Hx; eapply Labove; [exact Hfr1| rewrite Esp; lia
                                                                                          | exact I]|].
        split; [apply (rw_cells_agree bsegs m0 m1 _ _ FRs0); intros x Hx; eapply Labove; [exact Hfr1| rewrite Esp; lia
                                                                                          | exact I]|].
        split; [exact Hfile1|]. split; [exact Efd0|]. split; [rewrite Emode0; exact Hmode|].
        split; [exact Hrel1'|]. split; [exact Hgok1|]. split; [exact Hfresh1|]. split; [exact Hmsg1|].
        split; [exact Houtk1|].
        split; [exact HART1|]. split; [exact Hmi1|]. split; [exact Hstk1|].
        split; [exact Hfr1'|]. split; [exact Hsp01'|]. split; [split; [exact Hvsh1'| exact Hceil]|].
        split; [| split; [lia| split; [exact Hlk1'|]]].
        2: { pose proof HZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HerrZ0).
             destruct HerrZ0 as [ev Hev]. exists ev. eapply (rw_cells_agree bsegs m0 m1 _ _ Hev). intros x Hx.
             eapply Hclkeep; [exact Hfr1| apply Hcl_errno| cbn in Hx |- *; lia| exact I]. }
        assert (Ephg : gz_phi phi g = 0) by (unfold gz_phi; rewrite Hz0; reflexivity).
        assert (Epot1 : PhiN g0 + (C + KC) * (len - 0 - 0) = PhiN g + (C + KC) * len + C * gz_phi phi g0).
        { unfold gz_PhiN, gz_ind. rewrite Eain0, Ephg. ring. }
        rewrite Epot1. exact (cr_init C PHI0 HC _ _ _ _ _ _ _ Bci Ephi0 HCZ Hcr1'). }
      cbv beta iota.
      destruct Hr0 as [[-> Hsz0] | [-> Hszf]].
      * (* gz_init gave the buffers: on at 0x897a0 *)
        change (0 =? -1) with false. cbv iota.
        eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf2) _
                  (eq (MS (mkR (wz 0x99398) (wz (bv_unsigned sp + -144)) gp tp u0 u1 u2 (wz file) (wz (file + 40))
                               (gzw 0) (wz (-1)) b2 b3 b4 b5 b6 b7 s2 s3 s4 (wz 2147450880) s6 s7 s8 s9 s10 s11 u3
                               u4 u5 u6)
                          F1 (wz 0x993a0) fc1 None m1 (seg_rom bsegs))) cf2 mat_stable_true
                  (asta_pin RT Σ1 _ _ cf2 HA2e)).
        { intros ms <-. replace (ret_pc (wz 0x99398)) with (wz 0x99398) by (apply bv_eq; vm_compute; reflexivity). rewrite gzw_wz. zstep. zstep. first [if_lit | br Kr]. rewrite <- gzw_wz.
          apply evt_done. reflexivity. }
        intros ms3 c3 <- HA3.
        exact (zr_aint g len file Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 Henv0 Hmode
                 Hwr Hnz Hhi Hsep ltac:(lia) Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr Σ1 g0 st0 m1 (fun _ => True) (cfg_model cf2)
                 c3 (wz 0x99398) u0 u1 u2 (gzw 0) (wz (-1)) b2 b3 b4 b5 b6 b7 s2 s3 s4 s7 s6 s8 s10 s9 s11 u3 u4 u5 u6 F1
                 fc1 Hzi1 Hfc1 ltac:(clear - Hsz0; lia) fdfs_only_true mat_stable_true HA3).
      * (* gz_init failed: -1 *)
        change (-1 =? -1) with true. cbv iota. rewrite gret_mret.
        eapply (zr_ret g g0 len file 0 (-1) Σ Σ1); [exact Hzi1| lia| exact mat_stable_true| exact (asta_pin RT Σ1 _ _ cf2 HA2e)|].
        intros ms <-. replace (ret_pc (wz 0x99398)) with (wz 0x99398) by (apply bv_eq; vm_compute; reflexivity). rewrite gzw_wz.
        zstep. zstep. first [if_lit | br Kr].
        eapply (zr_exit g g0 len file 0 (-1) Σ Σ1); [exact Henv0| exact Hmode| exact Hzi1| exact Hfc1| lia
                                                   | right; reflexivity| intros E; discriminate E
                                                   | rewrite Eain0; exact Hain0| intros E; exfalso; exact (E Es0)
                                                   | exact Hlo144| exact Hsp63| exact Hnz| exact Hhi].
  - (* the buffers allocated: on at 0x897a0 *)
    rewrite (proj2 (Z.eqb_neq (g_size g) 0) Ns0). rewrite gbind_mbind, gret_mret. apply implMA_mret_bind.
    cbv beta iota. change (0 =? -1) with false. cbv iota.
    eapply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
              (eq (MS (mkR ra (wz (bv_unsigned sp + -144)) gp tp t0 t1 t2 (wz file) (wz (file + 40)) (wz (g_size g))
                           x1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz 2147450880) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (wz 0x993a0) fc None m0 (seg_rom bsegs))) c' Hms HA0).
    { intros ms <-.
      zstep. rewrite sx32_wz by lia. zstep. br K1.
      apply evt_done. reflexivity. }
    intros ms3 c3 <- HA3.
    exact (zr_aint g len file Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo j0 j8 j16 j24 Henv0 Hmode Hwr
             Hnz Hhi Hsep ltac:(lia) Hpm Hlo Hsp Hsp0 Htop Hfk Hcr Hlvr Σ g s m0 PMc (cfg_model cf) c3 ra t0 t1 t2
             (wz (g_size g)) x1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s6 s8 s10 s9 s11 t3 t4 t5 t6 F fc HZ0 Hfc Ns0 Hfd Hms HA3).
Qed.

End ZWalk.

(** gz_zero at [cr_bytesa], gz_init at its table entries. *)
Theorem gz_zero_okA : gz_zero_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                        env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C KC phi PHI0.
Proof using Hinit Hmemset Hcomp HPHI0 Hphi HKC HC Hlvi Hcri Hfkc Hfki Hnobs AF Hzri Hzrd Hwr_frame Hlaws Halign client Hstk_rt Hstk_m Hstk_c Hstk_i Hpcm Hpcc Hpci Hpc cstack_of cpc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "MARK-START gz_zero_okA".
  unfold gz_zero_stmtA.
  intros g file H1 H2 H3 H4 H5 H6 H7 H8.
  exact (gz_zero_walkA (cr_zeroa C KC phi PHI0 (cr_of FGz_init) g) (cr_of FGz_init) (lv_of FGz_init)
           (lv_of FGz_zero) Hcri Hlvi g file H1 H2 H3 H4 H5 H6 H7 H8 (fun _ => conj (Z.le_refl _) (Nat.le_refl _))
           (Z.le_refl _)).
Qed.

(** gz_zero once the buffers exist, at [cr_bytes]: no gz_init part and no live chunk. *)
Theorem gz_zero_ok2A : gz_zero_stmt2A gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames wr_ok RT nstep fk_of C KC phi.
Proof using Hinit Hmemset Hcomp HPHI0 Hphi HKC HC PHI0 Hlvi Hfkc Hfki lv_of cr_of Hnobs AF Hzri Hzrd Hwr_frame Hlaws Halign client Hstk_rt Hstk_m Hstk_c Hstk_i Hpcm Hpcc Hpci Hpc cstack_of cpc_of gunr_munr gbind_mbind gret_mret Hclkeep Hcl_errno.
  idtac "MARK-START gz_zero_ok2A".
  unfold gz_zero_stmt2A.
  intros g file H1 H2 H3 H4 H5 H6 H7 H8 Hsz.
  assert (HCZ : cr_zeroa C KC phi PHI0 0 g <= cr_zero C KC phi g).
  { unfold cr_zeroa, cr_alloc. rewrite (proj2 (Z.eqb_neq (g_size g) 0) Hsz). lia. }
  exact (gz_zero_walkA (cr_zero C KC phi g) 0 0 0 (Z.le_refl 0) (Nat.le_refl 0) g file H1 H2 H3 H4 H5 H6 H7 H8
           (fun E => False_ind _ (Hsz E)) HCZ).
Qed.

End Gzzero.
