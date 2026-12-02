(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* B twin: the UBSan alignment arms' low bits. *)
Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Notation wz := (Z_to_bv 64).

(** A store of the zero register reaches the stepper as literal bytes; restate them as a cell's (GzP.GzClearP's). *)
Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Ltac zs0 := zstep; zfix.

(** gzclearerr's free site (0x88d68, after the call at 0x88d64) is in the runtime's allocation-site table. *)
Lemma ce_site : In 0x89480 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Section Gzclearerr.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGzclearerr = 0x893ac.
Hypothesis Hcpc : cpc_of CFree = 0x58a6c.
Hypothesis Hstk_f : 48 + cstack_of CFree <= stack_of FGzclearerr.
Hypothesis Hstk_rt : 48 + RT_STACK <= stack_of FGzclearerr.
(** gzclearerr's free site is in the runtime's allocation-site table (adds the gz-layer
    sites; closed and decidable on the final stage). *)
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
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
Hypothesis Hcr0 : 0 <= cr_of FGzclearerr.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation tail_K := (GzKeepB.tail_K addr dblocks iblocks).

(** ** The model's handles *)

Definition ce_g1 (g : G) : G := if g_mode g =? GZ_READ then set_past 0 (set_eof 0 g) else g.
Definition ce_e (g : G) (v : Z) : Z := if g_mode g =? GZ_READ then 0 else v.
Definition ce_g3 (g : G) : G := set_err Z_OK (set_msg None (ce_g1 g)).

Lemma ce_g3_eqs : forall g : G,
  g_self (ce_g3 g) = g_self g /\ g_x (ce_g3 g) = g_x g /\ g_mode (ce_g3 g) = g_mode g /\ g_fd (ce_g3 g) = g_fd g
  /\ g_path (ce_g3 g) = g_path g /\ g_size (ce_g3 g) = g_size g /\ g_want (ce_g3 g) = g_want g
  /\ g_in (ce_g3 g) = g_in g /\ g_out (ce_g3 g) = g_out g /\ g_direct (ce_g3 g) = g_direct g
  /\ g_how (ce_g3 g) = g_how g /\ g_start (ce_g3 g) = g_start g /\ g_level (ce_g3 g) = g_level g
  /\ g_strategy (ce_g3 g) = g_strategy g /\ g_reset (ce_g3 g) = g_reset g /\ g_skip (ce_g3 g) = g_skip g
  /\ g_seek (ce_g3 g) = g_seek g /\ g_strm (ce_g3 g) = g_strm g /\ g_err (ce_g3 g) = Z_OK /\ g_msg (ce_g3 g) = None
  /\ g_eof (ce_g3 g) = ce_e g (g_eof g) /\ g_past (ce_g3 g) = ce_e g (g_past g).
Proof. intros g. unfold ce_g3, ce_g1, ce_e. destruct (g_mode g =? GZ_READ); cbn; repeat split. Qed.

Lemma ce_g3_none : forall g : G, g_msg g = None -> set_err Z_OK (ce_g1 g) = ce_g3 g.
Proof.
  intros g Em. unfold ce_g3, ce_g1. destruct (g_mode g =? GZ_READ); destruct g; cbn in Em |- *; rewrite Em;
    reflexivity.
Qed.

Lemma ce_head3 : forall (g : G) nxt inp outp start skip how e1 e2 rst pad0 pad1,
  head_cells addr (ce_g3 g) nxt inp outp start skip how e1 e2 rst pad0 pad1 =
  gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
          inp outp (g_direct g) how start e1 e2 (g_level g) (g_strategy g) rst skip (g_seek g) 0 0
          (pad0_14 (ce_g3 g) pad0) pad1.
Proof. intros. unfold ce_g3, ce_g1, head_cells, msg_addr. destruct (g_mode g =? GZ_READ); reflexivity. Qed.

(* ce_g3 keeps mode, junk and again, so 1.4's pad0 bytes are the entry's *)
Lemma ce_pad3 : forall (g : G) pad0, pad0_14 (ce_g3 g) pad0 = pad0_14 g pad0.
Proof. intros. unfold ce_g3, ce_g1, pad0_14. destruct (g_mode g =? GZ_READ) eqn:E; cbn; rewrite ?E; reflexivity. Qed.

(** The fields after eof and past are cleared (GzP.GzClearP's). *)
Lemma fields_eofpast : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (set_past 0 (set_eof 0 g)) inp outp nxt start skip ni no how 0 0 rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live in *. cbn [set_past set_eof g_size g_in g_out g_mode g_direct g_x g_start g_how
    g_eof g_past g_reset g_seek g_skip g_strm].
  split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
  split; [intros E; destruct (F4 E) as (? & ? & _ & _); repeat split; assumption|].
  (* 1.4: the writing conjunct pins past too; it is 0 in both the cell and the state *)
  split; [intros E; destruct (F5 E) as [Er _]; split; [exact Er| reflexivity]|].
  split; [exact F6|]. split; [exact F7| exact F8].
Qed.

Lemma ce_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (ce_g3 g) inp outp nxt start skip ni no how (ce_e g eof) (ce_e g past) rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao Hf. unfold ce_g3, ce_g1, ce_e.
  destruct (g_mode g =? GZ_READ); [exact (fields_eofpast g inp outp nxt start skip ni no how eof past rst ao Hf)|].
  exact Hf.
Qed.

(** The API invariant after the error is cleared (and eof / past, when reading); GzP.GzClearP's. *)
Lemma ce_api : forall (g g1 : G) mo, api_ok (Some g) ->
  g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_size g1 = g_size g -> g_want g1 = g_want g ->
  g_out g1 = g_out g -> g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_strm g1 = g_strm g ->
  g_junk g1 = g_junk g ->
  (* er_api's slot 16 (g_again = 0) needs again kept; ce_g3 keeps it *)
  g_again g1 = g_again g ->
  (g_eof g1 = 0 \/ g_eof g1 = g_eof g) ->
  api_ok (Some (set_err Z_OK (set_msg mo g1))).
Proof.
  intros g g1 mo Ha Ex Emd Efd Esz Ew Eout Edr Ehow Estrm Ejk Eag Heof g' E. injection E as <-.
  destruct (Ha g eq_refl) as (Hsrc & Hwr & Her).
  unfold src_ok, wr_api, er_api, fresh_ok, msg_ok, out_ok, comp_live, in_off in *.
  cbn [set_err set_msg g_x g_mode g_fd g_size g_want g_out g_direct g_how g_strm g_eof g_err g_msg g_junk g_again].
  rewrite ?Ejk.
  rewrite ?Ex, ?Emd, ?Efd, ?Esz, ?Ew, ?Eout, ?Edr, ?Ehow, ?Estrm.
  split; [exact Hsrc|]. split.
  - intros Hm. destruct (Hwr Hm) as (F1 & F2 & F3 & _ & F5).
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [unfold Z_OK, Z_MEM_ERROR; intros E; lia| exact F5].
  - intros Hm. destruct (Her Hm) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & _ & R13).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
    split; [destruct Heof as [-> | ->]; [left; reflexivity| exact R4]|].
    split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [left; reflexivity|].
    split; [exact R10|]. split; [exact R11|]. split; [unfold Z_OK, Z_MEM_ERROR; intros E; lia|].
    destruct R13 as (R13 & R14 & _ & R16). split; [exact R13|]. split; [exact R14|].
    split; [unfold Z_OK, Z_BUF_ERROR; intros E; lia|].
    (* 1.4 slot 16: again is kept *)
    rewrite Eag. exact R16.
Qed.

Lemma ce_api3 : forall g : G, api_ok (Some g) -> api_ok (Some (ce_g3 g)).
Proof.
  intros g Ha. unfold ce_g3, ce_g1. destruct (g_mode g =? GZ_READ).
  - apply (ce_api g _ None Ha); try reflexivity. left. reflexivity.
  - apply (ce_api g _ None Ha); try reflexivity. right. reflexivity.
Qed.

(** The result handle is sound (GzP.GzClearP's). *)
Lemma ce_ok : forall (g g1 : G) (mo : option (ptr * list Z)),
  gz_ok g -> g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_path g1 = g_path g ->
  g_size g1 = g_size g -> g_want g1 = g_want g -> g_in g1 = g_in g -> g_out g1 = g_out g ->
  g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_start g1 = g_start g ->
  g_level g1 = g_level g -> g_strategy g1 = g_strategy g -> g_reset g1 = g_reset g -> g_skip g1 = g_skip g ->
  g_seek g1 = g_seek g -> g_strm g1 = g_strm g -> g_again g1 = g_again g -> in_int (g_eof g1) -> in_int (g_past g1) ->
  gz_ok (set_err Z_OK (set_msg mo g1)).
Proof.
  intros g g1 mo Hg Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Estrm Eag Heof Hpast.
  pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live in *. cbn [set_err set_msg g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how
    g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm g_again].
  rewrite Ex, Emd, Efd, Ep, Esz, Ew, Ein, Eout, Edr, Ehow, Est, Elv, Estr, Ers, Esk, Esk2, Estrm, Eag.
  unfold in_int, Z_OK in *. repeat split; try assumption; try lia.
Qed.

Lemma ce_ok3 : forall g : G, gz_ok g -> gz_ok (ce_g3 g).
Proof.
  intros g Hg. pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold ce_g3, ce_g1. destruct (g_mode g =? GZ_READ).
  - apply (ce_ok g _ None Hg); try reflexivity; cbn; unfold in_int; lia.
  - apply (ce_ok g _ None Hg); try reflexivity; unfold in_int; lia.
Qed.

Lemma ce_step3 : forall g : G, gz_step (Some g) (Some (ce_g3 g)) 0.
Proof.
  intros g. split; [intros E; discriminate E|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
  pose proof (ce_g3_eqs g) as (_ & Ex & Emd & Efd & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esk & Esk2 & _).
  rewrite Emd, Efd. split; [reflexivity|]. split; [reflexivity|].
  unfold gz_used. rewrite Ex, Esk, Esk2. lia.
Qed.

Lemma ce_msg_ok : forall g : G, api_ok (Some g) -> not_rw g = false -> msg_ok g.
Proof.
  intros g Ha Hrw. destruct (Ha g eq_refl) as (_ & Hwr & Her).
  unfold not_rw in Hrw. apply negb_false_iff in Hrw. apply orb_true_iff in Hrw.
  destruct Hrw as [E|E]; apply Z.eqb_eq in E.
  - destruct (Her E) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & _). exact Hm.
  - destruct (Hwr E) as (_ & _ & _ & Hm & _). exact Hm.
Qed.

(** What gzclearerr owns before and after freeing the message. *)
Definition ce_O1 (g : G) : list (ptr * Z) :=
  (g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)].

Lemma ce_owned_none : forall g : G, g_msg g = None -> owned (Some (ce_g3 g)) = owned (Some g).
Proof.
  intros g Em. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, ce_g3, ce_g1.
  destruct (g_mode g =? GZ_READ); cbn [set_err set_msg set_past set_eof g_self g_size g_in g_out g_path g_msg g_strm];
    rewrite Em; reflexivity.
Qed.

Lemma ce_owned_some : forall (g : G) p bs, g_msg g = Some (p, bs) ->
  owned (Some g) = ce_O1 g ++ (p, zlen bs + 1) :: z_allocs dblocks iblocks g
  /\ owned (Some (ce_g3 g)) = ce_O1 g ++ z_allocs dblocks iblocks g.
Proof.
  intros g p bs Em. unfold ce_O1. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned. split.
  - rewrite Em. cbn [app]. f_equal. rewrite <- app_assoc. reflexivity.
  - unfold ce_g3, ce_g1, z_allocs. destruct (g_mode g =? GZ_READ);
      cbn [app set_err set_msg set_past set_eof g_self g_size g_in g_out g_path g_msg g_strm];
      f_equal; rewrite <- app_assoc; reflexivity.
Qed.

(** ** What a walk keeps of the handle *)

Lemma ce_head_keeps : forall (g : G) mA mB, ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(addr (g_self g), addr (g_self g) + 136)] mA mB -> wmono bsegs mA mB ->
  keeps bsegs (tail_K g) mA mB.
Proof.
  intros g mA mB Hdisj MUh WMh. apply (disj_all_keeps bsegs _ _ mA mB MUh WMh). unfold disj_all, GzKeepB.tail_K.
  constructor.
  - cbn. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - apply Forall_forall. intros iv Hiv.
    pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
    unfold GZ_STATE_SIZE in Hd. split; [lia| exact I].
Qed.

Lemma ce_tail_of_owned : forall (g : G) mA mB,
  keeps bsegs (fp_of addr (owned (Some g))) mA mB -> keeps bsegs (tail_K g) mA mB.
Proof.
  intros g mA mB H. eapply keeps_sub; [exact H|]. apply not_outside_sub. constructor.
  - exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
  - apply Forall_forall. intros iv Hiv. exists iv. split; [right; exact Hiv| lia].
Qed.

Lemma ce_tail3 : forall (g : G) mA mB, ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  keeps bsegs (tail_K g) mA mB -> keeps bsegs (tail_K (ce_g3 g)) mA mB.
Proof.
  intros g mA mB Hd Hr H.
  pose proof (ce_g3_eqs g)
    as (Es & _ & _ & _ & Ep & Esz & _ & Ein & Eout & _ & _ & _ & _ & _ & _ & _ & _ & Estrm & _ & Emsg & _ & _).
  destruct (fp_sub addr dblocks iblocks g (ce_g3 g) Es Ein Eout Ep (f_equal s_z Estrm) Esz (or_introl Emsg) Hd Hr)
    as (_ & _ & Hinc).
  apply (keeps_incl bsegs _ _ mA mB H). unfold GzKeepB.tail_K. rewrite Es.
  intros iv [E|Hiv]; [left; exact E| right; apply Hinc; exact Hiv].
Qed.

(** gzclearerr's result relation and its post at runtime state [Σ']. *)
Definition ce_R (f : option G) (file : Z) : option G -> St -> mem -> word -> Prop :=
  fun r s' m' _ => gzf s' m' file r /\ gz_step f r 0 /\ api_ok r /\ pot_keep f r.

(** gzclearerr changes err, eof and past only, so the potential does not grow. *)
Lemma ce_pot3 : forall g : G, pot_keep (Some g) (Some (ce_g3 g)).
Proof.
  intros g g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  unfold ce_g3, ce_g1, ce_e. destruct (g_mode g =? GZ_READ); cbn; (split; [reflexivity| intros _; repeat split]).
Qed.

Definition ce_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : option G) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               [] [] (fun r => owned r) (ce_R f file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The handle after the walk: its new head cells, the rest kept from the entry ([GzKeepB.gz_rel_move]). *)
Lemma ce_close : forall (g : G) (s' : St) (m mF : mem) nxt inp outp start skip ni no ti to how eof past rst ao
    pad0 pad1 p1 p2 a0',
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  keeps bsegs (tail_K (ce_g3 g)) m mF ->
  rw_cells bsegs mF (addr (g_self g))
    (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
             inp outp (g_direct g) how start (ce_e g eof) (ce_e g past) (g_level g) (g_strategy g) rst skip
             (g_seek g) 0 0 (pad0_14 (ce_g3 g) pad0) pad1) ->
  ce_R (Some g) (addr (g_self g)) (Some (ce_g3 g)) s' mF a0'.
Proof.
  intros g s' m mF nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 a0'
         Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Kt Hhead.
  pose proof (ce_g3_eqs g) as (Es & Ex & Emd & Efd & Ep & Esz & Ew & Ein & Eout & Edr & Ehow & Est & Elv & Estr & Ers &
                               Eskip & Eseek & Estrm & Eerr & Emsg & Eeof & Epast).
  split; [|split; [exact (ce_step3 g)| split; [exact (ce_api3 g Hapi)| exact (ce_pot3 g)]]].
  split.
  - split; [exact (f_equal addr (eq_sym Es))|].
    eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m mF g (ce_g3 g) nxt inp outp
              start skip ni no ti to how (ce_e g eof) (ce_e g past) rst ao pad0 pad1 p1 p2 Hzs Hmem Hz Hdisj Hrng
              (proj1 (Hapi g eq_refl)) Es Ein Eout Ep Estrm Esz Emd Edr).
    + unfold gz_live. rewrite Emd, Ers. reflexivity.
    + left. exact Emsg.
    + exact Kt.
    + rewrite ce_head3. exact Hhead.
    + exact (ce_fields g inp outp nxt start skip ni no how eof past rst ao Hfields).
  - intros g' E. injection E as <-. split; [exact (ce_ok3 g Hgok)| split; assumption].
Qed.

(** ** The machine walk *)

(** The epilogue at 0x88d88 (ra, s0..s3 back, the frame popped, the return), at runtime state [Σ'] from memory
    [m2], whose frame cells are the entry's. *)
Lemma ce_exit : forall (f r : option G) (file : Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 x2 x3 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : list byte),
  env_A addr env cl_live cl_frames RT Σ' c s2' m2 (owned r) sp tp lo ->
  frame c s s2' m m2 sp [] ->
  rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -48) ->
  ce_R f file r s2' m2 a0 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (ce_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x894a0) fc None m2 (seg_rom bsegs)).
Proof.
  intros f r file Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 x2 x3 a0 a1
         a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc junk Henv2 Hfr FR HART Hmi Hstk HR Hfc Hlo Hsp63.
  pose proof Hstk as (Hlo0 & _ & _).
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
    split; [exact Kenv2|]. split; [exact Hfr|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -48) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL, or a handle neither reading nor writing: unchanged, through the epilogue. *)
Lemma ce_wexit : forall (f : option G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 ->
  lo <= bv_unsigned sp - stack_of FGzclearerr -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> not_rw g = true) ->
  evt bsegs (ce_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file f s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x893ac m).
Proof.
  intros f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hlo Hfc HART Hcall Hapi Hnrw.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Kf, Kenv, KART.
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct (Lown c s m m0 (owned f) sp tp lo Kenv) as [Henv0 Hfr0].
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  { exact WM. }
  { assumption. }
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. if_lit.
    eapply (ce_exit None None 0 Σ).
    - split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    - exact Hfr0.
    - exact FR.
    - exact HART0.
    - assumption.
    - exact Hstk0.
    - split; [split; [reflexivity| intros g E; discriminate E]|].
      split; [apply gz_step_same; lia| split; [intros g E; discriminate E| apply pot_keep_refl]].
    - exact Hfc.
    - lia.
    - unfold USTACK_TOP in Htop; lia. }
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
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  specialize (Hnrw g eq_refl).
  (* beqz a0: a handle *)
  zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; clear - KA Hal; lia).
  (* the shadow base; the check on mode passes; the mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  (* beq on GZ_WRITE: never; bne on GZ_READ: taken *)
  zstep. zstep. zstep. brf K2.
  1: { exfalso. apply mod64_int_eq_l in K2; [|lia|lia]. unfold not_rw, GZ_READ, GZ_WRITE in Hnrw.
       rewrite K2 in Hnrw. cbv in Hnrw. discriminate Hnrw. }
  zstep. zstep. zstep. brf K3.
  2: { exfalso. apply mod64_int_eq_l in K3; [|lia|lia]. unfold not_rw, GZ_READ, GZ_WRITE in Hnrw.
       rewrite K3 in Hnrw. cbv in Hnrw. discriminate Hnrw. }
  eapply (ce_exit (Some g) (Some g) (addr (g_self g)) Σ).
  - split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
  - exact Hfr0.
  - exact FR.
  - exact HART0.
  - assumption.
  - exact Hstk0.
  - split; [exact Hf0| split; [apply gz_step_same; lia| split; [exact Hapi| apply pot_keep_refl]]].
  - exact Hfc.
  - lia.
  - unfold USTACK_TOP in Htop; lia.
Qed.

(** At 0x88d24 (eof and past settled, gz_error's inlined part next): the machine state, and what the rest of the
    walk needs of memory [m1].  The head's eof and past are [ce_e g eof] / [ce_e g past] (0 when reading). *)
Definition ce_at24 (g : G) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : list byte) (a1 a2 : word),
    ms = MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7
               (wz 2147450880) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz 0x8943c) fc None m1 (seg_rom bsegs)
    /\ env c s m1 (owned (Some g)) sp tp lo /\ frame c s s m m1 sp [] /\ wmono bsegs m m1 /\ mem_inv bsegs m1
    /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -48)
    /\ rw_cells bsegs m1 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rw_cells bsegs m1 (addr (g_self g))
         (head_cells addr g nxt inp outp start skip how (ce_e g eof) (ce_e g past) rst pad0 pad1)
    /\ keeps bsegs (tail_K g) m m1.

(** From gzclearerr's entry to 0x88d24, for a reading or writing handle. *)
Lemma ce_w0 : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo -> a0 = wz (addr (g_self g)) ->
  rw_cells bsegs m (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  lo <= bv_unsigned sp - stack_of FGzclearerr -> ART RT Σ m -> call_ok RT Σ m sp lo -> not_rw g = false ->
  evt bsegs (ce_at24 g s m c lo Σ nxt inp outp start skip how eof past rst pad0 pad1
               ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x893ac m).
Proof.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1
         [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] Ha0 Hhead Hdisj Hgok Hnz Hhi Hlo HART Hcall Hrw.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  unfold GZ_STATE_SIZE in Hhi.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hpe.
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Khead, Kenv, KART.
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -48) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct (Lown c s m m0 (owned (Some g)) sp tp lo Kenv) as [Henv0 Hfr0].
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  { exact WM. }
  { assumption. }
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -48)) by exact Hst. clear Hst.
  assert (HinA : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some g))))
    by (left; reflexivity).
  assert (Hhead0 : rw_cells bsegs m0 (addr (g_self g))
                     (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_keeps _ m m0 _ _ (addr (g_self g)) (addr (g_self g) + GZ_STATE_SIZE) Hk0 HinA);
      [lia| |exact Khead].
    unfold head_cells. rewrite gz_head_size. change (Z.of_nat 128) with 128. unfold GZ_STATE_SIZE. lia. }
  clear Khead.
  pose proof (ce_tail_of_owned g m m0 Hk0) as Kt0.
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  unfold GZ_STATE_SIZE in Hacc.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 24) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 24) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m0 _ _ (addr (g_self g) + 88) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 88) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m0 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  assert (Hb1 : 0 <= (addr (g_self g) + 24) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 88) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  unfold head_cells, gz_head in Hhead0.
  (* beqz a0: a handle *)
  zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA1; try (exfalso; rewrite land7_mod_b in KA1; clear - KA1 Hal; lia).
  (* the shadow base; the check on mode passes; the mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  (* beq on GZ_WRITE: to 0x88d24; else bne on GZ_READ *)
  zstep. zstep. zstep. brf K2.
  2: (zstep; zstep; zstep; brf K3).
  2: { exfalso. assert (Enr : not_rw g = true).
       { unfold not_rw. apply negb_true_iff. apply orb_false_iff. split; apply Z.eqb_neq.
         - unfold GZ_READ. intros E. apply K3. rewrite E. reflexivity.
         - unfold GZ_WRITE. intros E. apply K2. rewrite E. reflexivity. }
       congruence. }
  - (* writing: straight to 0x88d24 *)
    apply mod64_int_eq_l in K2; [|lia|lia].
    assert (Ew : (g_mode g =? GZ_READ) = false) by (rewrite K2; reflexivity).
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact Henv0|]. split; [exact Hfr0|]. split; [exact WM|]. split; [assumption|].
    split; [exact HART0|]. split; [exact Hstk0|]. split; [exact FR|].
    split; [unfold ce_e, head_cells, gz_head; rewrite Ew; exact Hhead0| exact Kt0].
  - (* reading: eof and past cleared first, each store behind its check *)
    apply mod64_int_eq_l in K3; [|lia|lia].
    assert (Er : (g_mode g =? GZ_READ) = true) by (rewrite K3; reflexivity).
    pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
    pose proof (keep_intro _ Hfr0) as Kfr0. clear Hfr0.
    pose proof (keep_intro _ HART0) as KART0. clear HART0.
    pose proof (keep_intro _ Hstk0) as Kstk0. clear Hstk0.
    pose proof (keep_intro _ FR) as KFR. clear FR.
    pose proof (keep_intro _ Kt0) as KKt0. clear Kt0.
    pose proof (keep_intro _ WM) as KWM. clear WM MU.
    pose proof (keep_intro _ Hk0) as KHk0. clear Hk0.
    pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m0) as MU2.
    pose proof (wmono_refl bsegs m0) as WM2.
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K4].
    zs0.
    lazymatch goal with MU : munch _ m0 ?m1, WM : wmono bsegs m0 ?m1 |- _ =>
      pose proof (art_live_store RT AF Σ m0 m1 (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g)) (addr (g_self g) + 136) KART0 Hin
                    ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM) as HART1;
      pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc1);
      unfold GZ_STATE_SIZE in Hacc1;
      pose proof (acc_zero_byte m1 _ _ (addr (g_self g) + 92) Hacc1 ltac:(lia)
                    ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 92) 8 ltac:(lia)); lia) ltac:(lia)) as SH3;
      pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH3 ltac:(cbn; lia)) as RD3;
      clear HART1 Hacc1
    end.
    rewrite Z.add_0_r in RD3. cbn [firstn skipn] in RD3.
    assert (Hb3 : 0 <= (addr (g_self g) + 92) ≫ 3 < 2 ^ 60).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
      apply Z.div_lt_upper_bound; lia. }
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
    zs0.
    unfold keep in Kenv0, Kfr0, KART0, Kstk0, KFR, KKt0, KWM, KHk0.
    lazymatch goal with Hm : mem_inv bsegs ?m2, MU : munch _ m0 ?m2, WM : wmono bsegs m0 ?m2 |- _ =>
      destruct (Lown c s m0 m2 (owned (Some g)) sp tp lo Kenv0
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                        unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                        destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                  WM Hm) as [Henv2 Hfr2];
      apply evt_done; do 4 eexists; split; [reflexivity|];
      split; [exact Henv2|]; split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr0 Hfr2)|];
      split; [exact (wmono_trans bsegs _ _ _ KWM WM)|]; split; [exact Hm|];
      split; [exact (art_live_store RT AF Σ m0 m2 (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g)) (addr (g_self g) + 136) KART0 Hin
                       ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM)|];
      split; [eapply (stk_transport_disjoint bsegs); [exact Kstk0| exact MU| exact WM|];
              cbn [disjoint_from]; split; [lia| exact I]|];
      split; [apply (rw_cells_agree bsegs m0 m2 _ _ KFR); intros x Hx; apply MU; cbn [outside];
              split; [lia| exact I]|];
      split; [unfold ce_e, head_cells, gz_head; rewrite Er; cbv iota; assumption|
              exact (keeps_trans bsegs _ _ _ _ KKt0 (ce_head_keeps g m0 m2 Hdisj MU WM))]
    end.
Qed.

(** From 0x88d24 with no message: err cleared (a store behind its check), then the epilogue. *)
Lemma ce_wnomsg : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte) ms,
  tp = wz TP_A -> Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) (owned (Some g)) ->
  incl (cl_live c) (rt_live RT Σ) -> incl (cl_frames c) (rt_frames RT Σ) ->
  (length (rt_live RT Σ) <= length (cl_live c) + length (owned (Some g)))%nat ->
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  g_msg g = None -> frm0 fc -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  rt_sp0 RT Σ - STACK_WIN <= lo ->
  ce_at24 g s m c lo Σ nxt inp outp start skip how eof past rst pad0 pad1
    ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ms ->
  evt bsegs (ce_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
               (Some (ce_g3 g)) s) ms.
Proof.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 ms
         Htp Hlive Hcl Hcf Hbd Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Em Hfc Hlo Hsp63 Hsp0
         (m1 & junk & a1 & a2 & -> & Henv1 & Hfr1 & WM1 & Hmi1 & HART1 & Hstk1 & FR1 & Hhead1 & Kt1).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  unfold GZ_STATE_SIZE in Hhi.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m1 _ _ (addr (g_self g) + 128) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 128) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m1 _ _ (addr (g_self g) + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  assert (Hb1 : 0 <= (addr (g_self g) + 128) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  unfold head_cells, gz_head, msg_addr in Hhead1. rewrite Em in Hhead1. cbv beta iota in Hhead1.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ Hfr1) as Kfr1. clear Hfr1.
  pose proof (keep_intro _ HART1) as KART1. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk1. clear Hstk1.
  pose proof (keep_intro _ FR1) as KFR1. clear FR1.
  pose proof (keep_intro _ Kt1) as KKt1. clear Kt1.
  pose proof (keep_intro _ WM1) as KWM1. clear WM1.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m1) as MU2.
  pose proof (wmono_refl bsegs m1) as WM2.
  (* the check on msg passes; msg is NULL: to 0x88d74 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. zstep. zstep. first [if_lit | br K2].
  (* the check on err passes; err := 0 *)
  zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zs0.
  unfold keep in Kenv1, Kfr1, KART1, Kstk1, KFR1, KKt1, KWM1.
  (* the head's pad0 bytes as ce_close states them (ce_pad3) *)
  try (match goal with H : rw_cells bsegs _ (addr (g_self g)) _ |- _ => rewrite <- (ce_pad3 g) in H end).
  lazymatch goal with Hm : mem_inv bsegs ?m2, MU : munch _ m1 ?m2, WM : wmono bsegs m1 ?m2 |- _ =>
    destruct (Lown c s m1 m2 (owned (Some g)) sp tp lo Kenv1
                ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                      unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                      destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                WM Hm) as [Henv2 Hfr2];
    eapply (ce_exit (Some g) (Some (ce_g3 g)) (addr (g_self g)) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              c s s m m2 lo);
    [ rewrite (ce_owned_none g Em); split; [exact Henv2| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]]
    | exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr1 Hfr2)
    | apply (rw_cells_agree bsegs m1 m2 _ _ KFR1); intros x Hx; apply MU; cbn [outside]; split; [lia| exact I]
    | exact (art_live_store RT AF Σ m1 m2 (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g)) (addr (g_self g) + 136) KART1 Hin
               ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM)
    | exact Hm
    | eapply (stk_transport_disjoint bsegs); [exact Kstk1| exact MU| exact WM|];
      cbn [disjoint_from]; split; [lia| exact I]
    | eapply (ce_close g s m m2); try eassumption;
      first [ exact (ce_tail3 g m m2 Hdisj Hrng (keeps_trans bsegs _ _ _ _ KKt1 (ce_head_keeps g m1 m2 Hdisj MU WM)))
            | assumption ]
    | exact Hfc
    | lia
    | exact Hsp63 ]
  end.
Qed.

(** At free's entry (ASan 0x5878c, the call at 0x88d64 returning to 0x88d68). *)
Definition ce_fentry (g : G) (p : ptr) (sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m1 : mem) : machine_state -> Prop :=
  fun ms => exists a1 a2 : word,
    ms = entry_st (wz 0x89480) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120))
           (wz (addr (g_self g) + 128)) (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 (wz 2147450880)
           (wz ((addr (g_self g) + 128) ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x58a6c m1.

(** From 0x88d24 with a message (and not Z_MEM_ERROR) to free's entry: the checks on msg and err pass. *)
Lemma ce_w1 : forall (g : G) (p : ptr) (bs : list Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m1 : mem) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  ART RT Σ m1 -> In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ) ->
  rw_cells bsegs m1 (addr (g_self g))
    (head_cells addr g nxt inp outp start skip how (ce_e g eof) (ce_e g past) rst pad0 pad1) ->
  gz_ok g -> g_msg g = Some (p, bs) -> g_err g <> Z_MEM_ERROR -> 0 < addr p < 2 ^ 63 ->
  evt bsegs (ce_fentry g p sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1)
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7
             (wz 2147450880) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x8943c) fc None m1 (seg_rom bsegs)).
Proof.
  intros g p bs ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 Σ
         nxt inp outp start skip how eof past rst pad0 pad1 HART Hin Hhead Hgok Em Hne Hp.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART Hin) as (Hp0 & Hpe & _).
  pose proof (af_sp0_range RT AF Σ m1 HART) as Hsp0r. unfold SEGTOP_A, STACK_WIN, USTACK_TOP in Hsp0r.
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  unfold STACK_WIN in Hpe.
  pose proof (acc_zero_byte m1 _ _ (addr (g_self g) + 128) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 128) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (acc_zero_byte m1 _ _ (addr (g_self g) + 120) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH2.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  pose proof (bytes_at_ov_read bsegs m1 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  assert (Hb1 : 0 <= (addr (g_self g) + 128) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  unfold head_cells, gz_head, msg_addr in Hhead. rewrite Em in Hhead. cbv beta iota in Hhead.
  (* the check on msg passes; msg is not NULL *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. zstep. zstep. br K2.
  (* the check on err passes; err is not Z_MEM_ERROR *)
  zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. brf K4.
  1: { exfalso. apply Hne. unfold Z_MEM_ERROR.
       first [ lia
             | (apply mod64_int_eq_l in K4; [lia|lia|lia])
             | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ]. }
  (* mv a0,a1; jal free *)
  zstep. zstep.
  apply evt_done. do 2 eexists. reflexivity.
Qed.

(** free's post, as its [call_contract_Au] gives it back at gzclearerr's call. *)
Definition ce_fpost (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (r : unit) (s' : St)
    (sp gp tp s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x89480) (wz (bv_unsigned sp + -48)) gp tp
               (wz (addr (g_self g) + 120)) (wz (addr (g_self g) + 128)) (wz 2147450880)
               (wz ((addr (g_self g) + 128) ≫ 3 + 2147450880)) s4 s5 s6 s7 s8 s9 s10 s11 c s m1 lo
               [] (fp_of addr (ce_O1 g ++ z_allocs dblocks iblocks g)) (fun _ => ce_O1 g ++ z_allocs dblocks iblocks g)
               (fun _ _ _ _ => True) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -48))) lo m1 (ms_mem ms').

(** From free's return (0x88d68): msg cleared, err cleared (each store behind its check), then the epilogue. *)
Lemma ce_w2 : forall (g : G) (p : ptr) (bs : list Z) (r : unit) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m m1 : mem) (c : Cl) (s s' : St) (lo : Z)
    (junk : list byte) (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte) ms,
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  frame c s s m m1 sp [] ->
  rw_cells bsegs m1 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m1 (addr (g_self g))
    (head_cells addr g nxt inp outp start skip how (ce_e g eof) (ce_e g past) rst pad0 pad1) ->
  keeps bsegs (tail_K g) m m1 ->
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  g_msg g = Some (p, bs) ->
  lo + 48 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> rt_sp0 RT Σ' - STACK_WIN <= lo ->
  ce_fpost g s m1 c lo Σ' r s' sp gp tp s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  evt bsegs (ce_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
               (Some (ce_g3 g)) s') ms.
Proof.
  intros g p bs r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s' lo junk
         nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 ms
         Henv Htp Hfr1 FR1 Hhead1 Kt1 Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Em Hlo Hsp63 Hsp0' [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  unfold GZ_STATE_SIZE in Hhi.
  destruct (ce_owned_some g p bs Em) as [EOg EO3].
  pose proof (ce_g3_eqs g) as (Es & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & Hkp2 & _).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs48 in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -48)) in Hstk2.
  cbv beta in Henv2, Hlive2, Hbd2. rewrite <- EO3 in Henv2, Hlive2, Hkp2, Hbd2.
  replace (ret_pc (wz 562304)) with (wz 562304) by (apply bv_eq; vm_compute; reflexivity).
  (* the frame and the head survive the call *)
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs48; lia| exact I]. }
  assert (HinA : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some (ce_g3 g))))).
  { left. rewrite Es. reflexivity. }
  assert (Hhead2 : rw_cells bsegs m2 (addr (g_self g))
                     (head_cells addr g nxt inp outp start skip how (ce_e g eof) (ce_e g past) rst pad0 pad1)).
  { apply (rw_cells_keeps _ m1 m2 _ _ _ _ Hkp2 HinA); [lia| |exact Hhead1].
    unfold head_cells. rewrite gz_head_size. change (Z.of_nat 128) with 128. unfold GZ_STATE_SIZE. lia. }
  clear Hhead1.
  assert (Kt2 : keeps bsegs (tail_K (ce_g3 g)) m m2).
  { exact (keeps_trans bsegs _ _ _ _ (ce_tail3 g m m1 Hdisj Hrng Kt1) (ce_tail_of_owned (ce_g3 g) m1 m2 Hkp2)). }
  (* env back at gzclearerr's sp *)
  pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 48) with 48 in Hsfr. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (Lpop c s' m2 _ sp _ tp lo s m _ Henv2 Henv ltac:(rewrite Hs48; lia) ltac:(rewrite Hs48; exact Hsfr))
    as Henv3.
  assert (Hfr12 : frame c s s' m m2 sp []).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs48; lia) (fun x H => H))). }
  clear Henv2 Hfr2 Hsfr FR1 Kt1 Hkp2.
  (* the state block, live at Σ': the shadow of msg (+120) *)
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ')).
  { rewrite Forall_forall in Hlive2. apply (Hlive2 (g_self g, GZ_STATE_SIZE)). left. rewrite Es. reflexivity. }
  pose proof (af_acc_live RT AF Σ' m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ' m2 _ _ HART2 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (acc_zero_byte m2 _ _ (addr (g_self g) + 128) Hacc ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 128) 8 ltac:(lia)); lia) ltac:(lia)) as SH1.
  pose proof (bytes_at_ov_read bsegs m2 _ _ 0 1 SH1 ltac:(cbn; lia)) as RD1.
  rewrite Z.add_0_r in RD1. cbn [firstn skipn] in RD1.
  assert (Hb1 : 0 <= (addr (g_self g) + 128) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hb2 : 0 <= (addr (g_self g) + 120) ≫ 3 < 2 ^ 60).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; lia. }
  clear Hacc.
  unfold head_cells, gz_head, msg_addr in Hhead2. rewrite Em in Hhead2. cbv beta iota in Hhead2.
  pose proof (keep_intro _ Henv3) as Kenv3. clear Henv3.
  pose proof (keep_intro _ Hfr12) as Kfr12. clear Hfr12.
  pose proof (keep_intro _ HART2) as KART2. clear HART2.
  pose proof (keep_intro _ Hstk2) as Kstk2. clear Hstk2.
  pose proof (keep_intro _ FR2) as KFR2. clear FR2.
  pose proof (keep_intro _ Kt2) as KKt2. clear Kt2.
  pose proof (keep_intro _ Hlive2) as Klive2. clear Hlive2.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m2) as MU3.
  pose proof (wmono_refl bsegs m2) as WM3.
  (* the check on msg passes; msg := NULL *)
  zstep. zstep. first [if_lit | br K1].
  zs0.
  (* the shadow of err (+116), in the memory after that store *)
  lazymatch goal with MU : munch _ m2 ?m3, WM : wmono bsegs m2 ?m3 |- _ =>
    pose proof (art_live_store RT AF Σ' m2 m3 (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g)) (addr (g_self g) + 136) KART2 Hin
                  ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM) as HART3;
    pose proof (af_acc_live RT AF Σ' m3 _ _ HART3 Hin) as (_ & Hacc3);
    unfold GZ_STATE_SIZE in Hacc3;
    pose proof (acc_zero_byte m3 _ _ (addr (g_self g) + 120) Hacc3 ltac:(lia)
                  ltac:(pose proof (Z.mod_pos_bound (addr (g_self g) + 120) 8 ltac:(lia)); lia) ltac:(lia)) as SH2;
    pose proof (bytes_at_ov_read bsegs m3 _ _ 0 1 SH2 ltac:(cbn; lia)) as RD2;
    clear HART3 Hacc3
  end.
  rewrite Z.add_0_r in RD2. cbn [firstn skipn] in RD2.
  (* the check on err passes; err := 0 *)
  zstep. zstep. zstep. zstep. first [if_lit | br K2].
  zs0.
  unfold keep in Kenv3, Kfr12, KART2, Kstk2, KFR2, KKt2, Klive2.
  (* the head's pad0 bytes as ce_close states them (ce_pad3) *)
  try (match goal with H : rw_cells bsegs _ (addr (g_self g)) _ |- _ => rewrite <- (ce_pad3 g) in H end).
  lazymatch goal with Hm : mem_inv bsegs ?m4, MU : munch _ m2 ?m4, WM : wmono bsegs m2 ?m4 |- _ =>
    destruct (Lown c s' m2 m4 (owned (Some (ce_g3 g))) sp tp lo Kenv3
                ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                      unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                      destruct Hx as [Hx _]; rewrite Es in Hx; cbn [outside];
                      split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                WM Hm) as [Henv4 Hfr4];
    eapply (ce_exit (Some g) (Some (ce_g3 g)) (addr (g_self g)) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
              s11 c s s' m m4 lo);
    [ split; [exact Henv4| split; [exact Htp| split; [exact Klive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]
    | exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr12 Hfr4)
    | apply (rw_cells_agree bsegs m2 m4 _ _ KFR2); intros x Hx; apply MU; cbn [outside]; split; [lia| exact I]
    | exact (art_live_store RT AF Σ' m2 m4 (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g)) (addr (g_self g) + 136) KART2 Hin
               ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM)
    | exact Hm
    | eapply (stk_transport_disjoint bsegs); [exact Kstk2| exact MU| exact WM|];
      cbn [disjoint_from]; split; [lia| exact I]
    | eapply (ce_close g s' m m4); try eassumption;
      first [ exact (keeps_trans bsegs _ _ _ _ KKt2 (ce_tail3 g m2 m4 Hdisj Hrng (ce_head_keeps g m2 m4 Hdisj MU WM)))
            | assumption ]
    | exact Hfc2
    | lia
    | exact Hsp63 ]
  end.
Qed.

(** ** The model side *)

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA bsegs node nstep obsF c0 s (fun a s' cf' => implMA bsegs node nstep obsF (k a) s' Q cf') cf ->
  implMA bsegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind bsegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA bsegs node nstep obsF (gret gops a) s Q cf.
Proof.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

Theorem gzclearerr_okA : gzclearerr_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                           env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzclearerr_stmtA, gz_contract_A, call_contract_A. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hat _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  unfold gzclearerr.
  assert (Hexit : (forall g, f = Some g -> not_rw g = true) ->
                  implMA bsegs node nstep obsF (gret gops f) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (ce_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s') cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzclearerr <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzclearerr)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned r)) cf).
  { intros Hn. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (ce_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file f s) cf Hms HAp).
    - intros ms <-. exact (ce_wexit f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                             s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hlo Hfc HART Hcall Hapi Hn).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia| exact (live_keep_refl _ _ _)]]]]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  destruct (not_rw g) eqn:Hrw; [apply Hexit; intros g' E; inversion E; subst g'; exact Hrw|].
  cbv beta iota zeta.
  change (if g_mode g =? GZ_READ then set_past 0 (set_eof 0 g) else g) with (ce_g1 g).
  destruct Hat as [Hf Ha0]. pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (ce_at24 g s m c lo Σ nxt inp outp start skip how eof past rst pad0 pad1
              ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc) cf Hms HAp).
  { intros ms <-. exact (ce_w0 g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1
                           Henv Ha0 Hhead Hdisj Hgok Hnz Hhi Hlo HART Hcall Hrw). }
  intros ms1 c1 H24 HA1.
  (* gz_error(state, Z_OK, NULL), inlined *)
  apply implMA_gbind. unfold gz_error.
  replace (g_msg (ce_g1 g)) with (g_msg g) by (unfold ce_g1; destruct (g_mode g =? GZ_READ); reflexivity).
  destruct (g_msg g) as [[p bs]|] eqn:Em.
  - (* a message: freed (never with Z_MEM_ERROR), then dropped *)
    pose proof (msg_addr_pos addr dblocks iblocks g p bs Hrng Em) as Hp.
    pose proof (ce_msg_ok g Hapi Hrw) as Hmok.
    assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; rewrite (Hmok E) in Em; discriminate Em).
    replace (g_err (ce_g1 g)) with (g_err g) by (unfold ce_g1; destruct (g_mode g =? GZ_READ); reflexivity).
    replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hne).
    cbv beta iota.
    apply implMA_gbind.
    destruct H24 as (m1 & junk & a1' & a2' & -> & Henv1 & Hfr1 & WM1 & Hmi1 & HART1 & Hstk1 & FR1 & Hhead1 & Kt1).
    assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
    pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
    unfold GZ_STATE_SIZE in Hpe.
    apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
             (ce_fentry g p sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1) c1 Hms HA1).
    { intros ms <-. exact (ce_w1 g p bs ra sp gp tp t0 t1 t2 s0 s1 a1' a2' a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3 t4 t5 t6 F fc m1 Σ nxt inp outp start skip how eof past rst pad0 pad1 HART1 Hin
                             Hhead1 Hgok Em Hne Hp). }
    intros ms2 c2 (a1'' & a2'' & ->) HA2.
    rewrite (gbind_mbind _ _ (gfree gops (Some p))).
    pose proof (Hfree (ce_O1 g) (z_allocs dblocks iblocks g) p (zlen bs + 1)) as HL. rewrite Hcpc in HL.
    destruct (ce_owned_some g p bs Em) as [EOg EO3].
    pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                         & Lcsep & Lcw).
    pose proof (Lpush c s m1 m1 (owned (Some g)) sp (wz (bv_unsigned sp + -48)) tp lo Henv1 ltac:(rewrite Esp; lia)
                  (munch_refl _ m1) (wmono_refl bsegs m1) Hmi1) as Henv1p.
    rewrite EOg in Henv1p.
    eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
    (* the entry config first: it fixes the call's registers and memory *)
    17: exact HA2.
    + exact HL.
    + apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact ce_site|].
      left. rewrite !unsigned_lit by lia. lia.
    + split; [exact Henv1p| split; [exact Htp| split; [rewrite <- EOg; exact Hlive| split; [exact Hcl| split; [exact Hcf| rewrite <- EOg; exact Hbd]]]]].
    + reflexivity.
    + constructor.
    + rewrite Esp. lia.
    + rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + exact Hfc.
    + exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
    + exact (pin_mat_stable PMc (cfg_model cf) Hms).
    + exact HART1.
    + split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
      split; [rewrite Esp; lia|]. rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    + rewrite Esp. lia.
    + lia.
    + lia.
    + lia.
    + intros r s' cf' (Σ' & HA3 & Hfr' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
      (* 1.4's gz_error has no x.have branch left at err = Z_OK here *)
      apply implMA_gret. cbv beta zeta.
      apply implMA_gret. cbv beta.
      change (set_err Z_OK (set_msg None (ce_g1 g))) with (ce_g3 g).
      rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf') _
               (ce_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                  (Some (ce_g3 g)) s') cf' mat_stable_true (asta_pin RT Σ' _ _ cf' HA3)).
      * intros ms3 Hms3. exact (ce_w2 g p bs r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s' lo junk
                                  nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 ms3
                                  Henv0 Htp Hfr1 FR1 Hhead1 Kt1 Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Em
                                  ltac:(lia) Hsp63 ltac:(rewrite Hsp0'; exact Hsp0) Hms3).
      * intros c'' H. destruct (asta_unpin RT Σ' (fun _ => True) _ _ c'' H) as [HA' _].
        exists Σ'. split; [exact HA'| split; [exact Hfr'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia|]]]]]].
        cbv beta in Hlk'. rewrite <- EOg, <- EO3 in Hlk'. exact Hlk'.
  - (* no message: err cleared *)
    cbv beta iota.
    (* as above, no x.have branch *)
    apply implMA_gbind. apply implMA_gret. cbv beta zeta.
    apply implMA_gret. cbv beta.
    rewrite (ce_g3_none g Em).
    rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (ce_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                (Some (ce_g3 g)) s) c1 Hms HA1).
    + intros ms <-. exact (ce_wnomsg g ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip ni no ti to how eof past rst ao
                             pad0 pad1 p1 p2 ms1 Htp Hlive Hcl Hcf Hbd Hzs Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Em
                             Hfc ltac:(lia) Hsp63 Hsp0 H24).
    + intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity| split; [lia| rewrite (ce_owned_none g Em); exact (live_keep_refl _ _ _)]]]]]].
Qed.

End Gzclearerr.
