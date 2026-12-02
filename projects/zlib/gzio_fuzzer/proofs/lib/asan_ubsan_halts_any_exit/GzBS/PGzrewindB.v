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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import UTrapB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzLeafB GzWalkAS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require GzHead14.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Local Ltac zs0 := zstep; zfix.

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** gzrewind's free site (0x87f74, after the call at 0x87f70) is in the runtime's allocation-site table. *)
Lemma rw_site : In 0x8868c ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Section Gzrewind.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Hypothesis Hpc : pc_of FGzrewind = 0x884a4.
Hypothesis Hcpc_l : cpc_of CLseek = 0xc7214.
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hstk_l : 64 + cstack_of CLseek <= stack_of FGzrewind.
Hypothesis Hstk_f : 64 + cstack_of CFree <= stack_of FGzrewind.
Hypothesis Hstk_rt : 64 + RT_STACK <= stack_of FGzrewind.
(** gzrewind's free site is in the runtime's allocation-site table. *)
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
Hypothesis Hcr0 : 0 <= cr_of FGzrewind.
Hypothesis Hlseek : lseek_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    cl_push law 9). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Lemma rw_errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_api := (GzContracts.res_api bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation tail2_K := (GzKeepB.tail2_K addr dblocks iblocks).

(** The art and shadow facts after stores into the state block's first [n] bytes since memory [m0]. *)
Local Ltac rd_now S m0 A n KART Hin a :=
  lazymatch goal with MU : munch _ m0 ?mc, WM : wmono bsegs m0 ?mc |- _ =>
    let HA := fresh "HA" in let Hac := fresh "Hac" in
    pose proof (art_live_store RT AF S m0 mc A GZ_STATE_SIZE A (A + n) KART Hin
                  ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM) as HA;
    pose proof (af_acc_live RT AF S mc _ _ HA Hin) as (_ & Hac);
    unfold GZ_STATE_SIZE in Hac; rd Hac mc a; clear HA Hac
  end.

(** ** The model's handles (GzP.GzRewindP's) *)

Definition rw_res (X : G) : G := set_ain 0 (set_pos 0 (set_err Z_OK X)).
(* 1.4's gz_reset on a reading
   handle, before its gz_error: x.have, past, eof, how, junk (-1), again and skip (with the ghost seek) reset *)
Definition rw_g0 (g : G) : G :=
  set_skip14 0 (set_again 0 (set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g)))))).
Definition rw_gS (g : G) : G := rw_res (set_msg None (rw_g0 g)).

(** 1.4's gz_reset stores junk (-1) at
    68 and again (0) at 76, inside pad0's second and third 4-byte runs.  The walk holds those runs as word cells
    while it stores ([rwk_cb_c4]) and lays them back as [gz_head] lays the result ([rw_pad0], [rwA_head14]). *)

Lemma rwk_recast : forall (m : mem) A cs cs', rw_cells bsegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells bsegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Hbs. split; [split; [exact Hwf'| rewrite Hbs; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbs, (cells_bytes_length cs Hwf). exact Hw.
Qed.

Lemma rwk_le4_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs L. unfold le4, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  change (bv_wrap 64 (bytes_le_to_Z bs)) with ((bytes_le_to_Z bs) mod 2^64)%Z.
  rewrite (Z_to_le_bytes_mod 4 _ 64) by lia. rewrite <- L. apply Rnd.Z_to_le_bytes_of_bytes.
Qed.

(** A 4-byte run as one word cell, so that a 4-byte store hits a cell of its width. *)
Lemma rwk_cb_c4 : forall (m : mem) A pre post (B : list byte), length B = 4%nat ->
  rw_cells bsegs m A (pre ++ CB 4 B :: post) -> rw_cells bsegs m A (pre ++ C4 (le_bytes_to_word B) :: post).
Proof.
  intros m A pre post B L H. pose proof H as [[Hwf _] _]. apply (rwk_recast m A _ _ H).
  - apply cells_wf_app in Hwf as [Hp [_ Hq]]. apply cells_wf_app. split; [exact Hp| split; [exact I| exact Hq]].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite (rwk_le4_bytes B L). reflexivity.
Qed.

(** rw_gS keeps rw_g0's mode, junk and again, so their pad0 bytes agree (stated, so the walks rewrite instead of
    leaving the conversion to eassumption, which was slow enough to time out) *)
Lemma rw_pad_gS : forall (g : G) X, pad0_14 (rw_g0 g) X = pad0_14 (rw_gS g) X.
Proof. reflexivity. Qed.

(** pad0 after gz_reset's read stores: the outer runs kept, junk -1 and again 0 in the middle ones. *)
Definition rw_pad0 (pad0 : list byte) : list byte :=
  firstn 4 pad0 ++ le4 (wz (-1)) ++ le4 (wz 0) ++ firstn 4 (skipn 12 pad0).

Lemma rwk_pad0_4444 : forall (g : G) (A B C D : list byte),
  length A = 4%nat -> length B = 4%nat -> length C = 4%nat -> length D = 4%nat ->
  firstn 4 (pad0_14 g (A ++ B ++ C ++ D)) = A
  /\ firstn 4 (skipn 4 (pad0_14 g (A ++ B ++ C ++ D)))
     = (if g_mode g =? GZ_READ then le4 (Z_to_bv 64 (g_junk g)) else B)
  /\ firstn 4 (skipn 8 (pad0_14 g (A ++ B ++ C ++ D))) = le4 (Z_to_bv 64 (g_again g))
  /\ firstn 4 (skipn 12 (pad0_14 g (A ++ B ++ C ++ D))) = D.
Proof.
  intros g A B C D LA LB LC LD.
  destruct A as [|a0 [|a1 [|a2 [|a3 [|]]]]]; try discriminate LA.
  destruct B as [|b0 [|b1 [|b2 [|b3 [|]]]]]; try discriminate LB.
  destruct C as [|c0 [|c1 [|c2 [|c3 [|]]]]]; try discriminate LC.
  destruct D as [|d0 [|d1 [|d2 [|d3 [|]]]]]; try discriminate LD.
  unfold pad0_14. destruct (g_mode g =? GZ_READ); cbn; repeat split; reflexivity.
Qed.

Lemma rwk_pad0_len : forall (g : G) pad0, (16 <= length pad0)%nat -> length (pad0_14 g pad0) = 16%nat.
Proof.
  intros g pad0 L. unfold pad0_14.
  destruct (g_mode g =? GZ_READ); rewrite !length_app, !length_firstn, ?length_skipn, ?length_le4; lia.
Qed.

Lemma rwk_len4 : forall (g : G) pad0 k, (16 <= length pad0)%nat -> (k <= 12)%nat ->
  length (firstn 4 (skipn k (pad0_14 g pad0))) = 4%nat.
Proof. intros g pad0 k L K. rewrite length_firstn, length_skipn, (rwk_pad0_len g pad0 L). lia. Qed.

Lemma rwk_firstn4 : forall (g : G) pad0, (16 <= length pad0)%nat -> firstn 4 (pad0_14 g pad0) = firstn 4 pad0.
Proof.
  intros g pad0 L. do 16 (destruct pad0 as [|? pad0]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); reflexivity.
Qed.

Lemma rwk_run4 : forall (g : G) pad0, (16 <= length pad0)%nat ->
  firstn 4 (skipn 12 (pad0_14 g pad0)) = firstn 4 (skipn 12 pad0).
Proof.
  intros g pad0 L. do 16 (destruct pad0 as [|? pad0]; [cbn in L; lia|]).
  unfold pad0_14. destruct (g_mode g =? GZ_READ); reflexivity.
Qed.

(** The head after gz_reset's read stores (word cells at 68 / 76 holding -1 / 0), as [gz_head] lays it for a reading
    result [g'] with junk -1 and again 0. *)
Lemma rwA_head14 : forall (m : mem) A (g g' : G) have nxt pos mode fd path size want inp outp direct how start eof past
                          level strategy rst skip seek err msg pad0 pad1,
  (16 <= length pad0)%nat -> g_mode g' = GZ_READ -> g_junk g' = -1 -> g_again g' = 0 ->
  rw_cells bsegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd);
     C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); C4 (wz (-1)); C4 (wz how);
     C4 (wz 0); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy); C4 (wz rst); CB 4 pad1;
     C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz msg)] ->
  rw_cells bsegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        rst skip seek err msg (pad0_14 g' (rw_pad0 pad0)) pad1).
Proof.
  intros m A g g' have nxt pos mode fd path size want inp outp direct how start eof past level strategy rst skip seek
         err msg pad0 pad1 L Hm Hj Ha H.
  rewrite (rwk_firstn4 g pad0 L), (rwk_run4 g pad0 L) in H.
  assert (LA : length (firstn 4 pad0) = 4%nat) by (rewrite length_firstn; lia).
  assert (LD : length (firstn 4 (skipn 12 pad0)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (rwk_pad0_4444 g' (firstn 4 pad0) (le4 (wz (-1))) (le4 (wz 0)) (firstn 4 (skipn 12 pad0)) LA eq_refl
              eq_refl LD) as (E1 & E2 & E3 & E4).
  pose proof H as [[Hwf _] _].
  apply (rwk_recast m A _ _ H).
  - unfold gz_head, rw_pad0. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl.
    cbn [cells_wf cell_wf] in Hwf |- *. rewrite ?length_le4. tauto.
  - unfold gz_head, rw_pad0. rewrite E1, E2, E3, E4, Hm, Z.eqb_refl, Hj, Ha. reflexivity.
Qed.
Section RwX.
Variables (g X : G).
Hypotheses (Es : g_self X = g_self g) (Ehv : x_have (g_x X) = 0) (Enx : x_next (g_x X) = x_next (g_x g))
  (Emd : g_mode X = g_mode g) (Efd : g_fd X = g_fd g) (Ep : g_path X = g_path g) (Esz : g_size X = g_size g)
  (Ew : g_want X = g_want g) (Ein : g_in X = g_in g) (Eout : g_out X = g_out g) (Edr : g_direct X = g_direct g)
  (Ehow : g_how X = LOOK) (Est : g_start X = g_start g) (Eeof : g_eof X = 0) (Epast : g_past X = 0)
  (Elv : g_level X = g_level g) (Estr : g_strategy X = g_strategy g) (Ers : g_reset X = g_reset g)
  (Esk : g_skip X = 0) (Esk2 : g_seek X = 0) (Estrm : g_strm X = g_strm g) (Emsg : g_msg X = None)
  (Ejk : g_junk X = -1) (Eag : g_again X = 0) (Er : g_mode g = GZ_READ).

Lemma rw_ok : gz_ok g -> gz_ok (rw_res X).
Proof.
  intros Hg. pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live, rw_res, set_ain, set_pos, set_strm, set_x in *.
  cbn [set_err g_x x_have x_next x_pos g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof
       g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm s_ain s_nout s_aout s_src s_z g_again].
  rewrite ?Ehv, ?Enx, ?Emd, ?Efd, ?Ep, ?Esz, ?Ew, ?Ein, ?Eout, ?Edr, ?Ehow, ?Est, ?Eeof, ?Epast, ?Elv, ?Estr, ?Ers, ?Esk, ?Esk2, ?Estrm, ?Eag.
  unfold in_int, POS_MAX, Z_OK, LOOK in *. repeat split; try assumption; try reflexivity; try lia.
Qed.

Lemma rw_api : api_ok (Some g) -> api_ok (Some (rw_res X)).
Proof.
  intros Ha g' E. injection E as <-. destruct (Ha g eq_refl) as (_ & _ & Her).
  unfold src_ok, wr_api, er_api, msg_ok, rw_res, set_ain, set_pos, set_strm, set_x.
  cbn [set_err g_x x_have x_next x_pos g_mode g_fd g_size g_want g_direct g_how g_eof g_err g_msg g_strm s_ain s_src
       s_z g_junk].
  rewrite ?Ehv, ?Enx, ?Emd, ?Efd, ?Esz, ?Ew, ?Edr, ?Ehow, ?Eeof, ?Estrm, ?Emsg, ?Ejk.
  split; [intros E; lia|]. split; [intros E; exfalso; rewrite Er in E; unfold GZ_READ, GZ_WRITE in E; lia|].
  intros _. destruct (Her Er) as (_ & R2 & _ & _ & _ & R6 & R7 & R8 & _ & R10 & R11 & _ & R13 & _).
  (* 1.4 er_api (r5 + slot 15): how LOOK, direct as it was, junk -1 (slot 14), Z_OK (slot 15 vacuous) *)
  split; [left; reflexivity|]. split; [exact R2|]. split; [reflexivity|]. split; [left; reflexivity|].
  split; [intros E; lia|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [left; reflexivity|].
  split; [exact R10|]. split; [exact R11|]. split; [intros _; reflexivity|].
  cbn [set_err g_out]. rewrite ?Eout. split; [exact R13|]. split; [left; reflexivity|].
  (* slot 16, gzrewind's handle keeps again 0 *)
  split; [unfold Z_OK, Z_BUF_ERROR; intros E; lia| exact Eag].
Qed.

Lemma rw_step : gz_ok g -> gz_step (Some g) (Some (rw_res X)) 0.
Proof.
  intros Hg. pose proof Hg as Hg'. gz_ok_parts Hg'. split; [intros E; discriminate E|].
  intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
  unfold rw_res, set_ain, set_pos, set_strm, set_x, gz_used.
  cbn [set_err g_x x_pos g_mode g_seek]. rewrite Emd, Esk2. split; [reflexivity|].
  unfold POS_MAX in *. destruct (g_seek g =? 0); cbn; lia.
Qed.

Lemma rw_fields : forall inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (rw_res X) inp outp nxt (g_start g) 0 ni no 0 0 0 rst ao.
Proof.
  intros inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live, rw_res, set_ain, set_pos, set_strm, set_x.
  cbn [set_err g_x x_have x_next x_pos g_mode g_size g_in g_out g_direct g_start g_how g_eof g_past g_reset g_seek
       g_skip g_strm s_ain s_src s_nout s_aout].
  rewrite ?Ehv, ?Enx, ?Emd, ?Esz, ?Ein, ?Eout, ?Edr, ?Est, ?Ehow, ?Eeof, ?Epast, ?Esk, ?Esk2, ?Estrm.
  split; [exact F1|]. split; [exact F2|]. split; [intros _ H; exfalso; exact (H Er eq_refl)|].
  split; [intros _; unfold LOOK; repeat split; reflexivity|].
  (* 1.4: the writing conjunct (reset, past) is refuted by the mode; skip is the model's, 0 *)
  split; [intros E; exfalso; exact (E Er)|]. split; [reflexivity|].
  split; [intros E; exfalso; exact (E eq_refl)|].
  split; [intros (_ & E & _); exfalso; rewrite Er in E; unfold GZ_READ, GZ_WRITE in E; lia|].
  intros E. exfalso. rewrite Er in E. unfold GZ_READ, GZ_WRITE in E. lia.
Qed.

End RwX.

Lemma rw_gS_self : forall g : G, g_self (rw_gS g) = g_self g.
Proof. reflexivity. Qed.

(** A handle's state block among what it owns, and live when what it owns is (for a variable handle, so a walk's
    kernel check never unfolds a concrete one). *)
Lemma rw_self_in : forall g' : G, In (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE) (fp_of addr (owned (Some g'))).
Proof. intros g'. left. reflexivity. Qed.

Lemma rw_self_live : forall (Σ : rts RT) (g' : G),
  Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) (owned (Some g')) ->
  In (addr (g_self g'), GZ_STATE_SIZE) (rt_live RT Σ).
Proof. intros Σ g' H. inversion H. assumption. Qed.

Lemma rw_gS_none : forall g : G, g_msg g = None -> rw_res (rw_g0 g) = rw_gS g.
Proof. intros g Em. unfold rw_gS, rw_res, rw_g0. destruct g; cbn in Em |- *; rewrite Em; reflexivity. Qed.

Lemma rw_shape_failA : forall r : option G * Z, snd r = -1 -> rw_shapeA r.
Proof. intros r E N. exfalso. exact (N E). Qed.

(** What gzrewind owns before and after freeing the message. *)
Definition rw_O1 (g : G) : list (ptr * Z) :=
  (g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
  ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)].

Lemma rw_owned_none : forall g : G, g_msg g = None -> owned (Some (rw_gS g)) = owned (Some g).
Proof.
  intros g Em. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned.
  transitivity ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: [] ++ z_allocs dblocks iblocks g);
    [reflexivity| rewrite Em; reflexivity].
Qed.

Lemma rw_owned_some : forall (g : G) p bs, g_msg g = Some (p, bs) ->
  owned (Some g) = rw_O1 g ++ (p, zlen bs + 1) :: z_allocs dblocks iblocks g
  /\ owned (Some (rw_gS g)) = rw_O1 g ++ z_allocs dblocks iblocks g.
Proof.
  intros g p bs Em. unfold rw_O1. cbn [GzContracts.owned]. unfold gz_allocs, gz_owned. split.
  - rewrite Em. cbn [app]. f_equal. rewrite <- app_assoc. reflexivity.
  - transitivity ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g)
                    ++ buf_allocs (g_out g)) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g);
      [reflexivity| cbn [app]; f_equal; rewrite <- app_assoc; reflexivity].
Qed.

(** ** What the walk keeps of the handle *)

Lemma rw_tail2_cover : forall (g' : G) K,
  In (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE) K -> incl (fp_of addr (gz_owned dblocks iblocks g')) K ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) (tail2_K g').
Proof.
  intros g' K H1 H2. constructor.
  - exists (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE). split; [exact H1|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
  - apply Forall_forall. intros iv Hiv. exists iv. split; [apply H2; exact Hiv| lia].
Qed.

Lemma rw_own_keeps : forall (g' : G) m m', keeps bsegs (fp_of addr (owned (Some g'))) m m' ->
  keeps bsegs (tail2_K g') m m'.
Proof.
  intros g' m m' H. eapply keeps_sub; [exact H|]. apply not_outside_sub. apply rw_tail2_cover;
    [left; reflexivity| intros iv Hiv; right; exact Hiv].
Qed.

Lemma rw_own_keeps2 : forall (g : G) m m', keeps bsegs (fp_of addr (owned (Some g))) m m' ->
  keeps bsegs (tail2_K (rw_gS g)) m m'.
Proof.
  intros g m m' H. eapply keeps_sub; [exact H|]. apply not_outside_sub. apply rw_tail2_cover;
    [left; reflexivity|].
  intros iv Hiv. right. unfold gz_owned, z_allocs, rw_gS, rw_res, rw_g0 in Hiv.
  cbn [set_ain set_pos set_strm set_x set_err set_msg set_seek set_how set_past set_eof set_have g_size g_in g_out g_path
       g_msg g_strm s_z] in Hiv.
  unfold gz_owned, z_allocs. unfold fp_of in Hiv |- *. rewrite ?map_app in Hiv |- *.
  cbn [map app] in Hiv |- *. apply in_app_or in Hiv. apply in_or_app.
  destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right].
  destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right].
  destruct (g_msg g) as [[p bs]|]; [right; exact Hiv| exact Hiv].
Qed.

(** The state block's first 176 bytes (its head and the z_stream's public part) lie in what a handle owns
    (GzP.GzRewindP's [rw_own_sub]). *)
Lemma rw_own_sub : forall (g g' : G) lo sp, g_self g' = g_self g ->
  sub_fp [(addr (g_self g), addr (g_self g) + 184)] ((lo, sp) :: fp_of addr (owned (Some g'))).
Proof.
  intros g g' lo sp Es x [_ Hx]. unfold GzContracts.owned, gz_allocs, fp_of in Hx. cbn [map outside fst snd] in Hx.
  rewrite Es in Hx. destruct Hx as [Hx _]. cbn [outside]. split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

(** Stores inside the state block's first [n] bytes (its head, or the head and the z_stream's public part) keep
    what the result keeps. *)
Lemma rw_kst : forall (g : G) n mA mB, n <= GZ_OFF_STRM + ZSTREAM_PUB ->
  incl (fp_of addr (gz_owned dblocks iblocks (rw_gS g))) (fp_of addr (gz_owned dblocks iblocks g)) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  munch [(addr (g_self g), addr (g_self g) + n)] mA mB -> wmono bsegs mA mB ->
  keeps bsegs (tail2_K (rw_gS g)) mA mB.
Proof.
  intros g n mA mB Hn Hinc Hdisj MUh WMh. apply (disj_all_keeps bsegs _ _ mA mB MUh WMh). unfold disj_all, GzKeepB.tail2_K.
  constructor.
  - cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *. split; [lia| exact I].
  - apply Forall_forall. intros iv Hiv. apply Hinc in Hiv.
    pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
    unfold GZ_STATE_SIZE, GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
Qed.

Lemma rw_incl : forall g : G,
  incl (fp_of addr (gz_owned dblocks iblocks (rw_gS g))) (fp_of addr (gz_owned dblocks iblocks g)).
Proof.
  intros g iv Hiv. unfold gz_owned, z_allocs, rw_gS, rw_res, rw_g0 in Hiv.
  cbn [set_ain set_pos set_strm set_x set_err set_msg set_seek set_how set_past set_eof set_have g_size g_in g_out g_path
       g_msg g_strm s_z] in Hiv.
  unfold gz_owned, z_allocs. unfold fp_of in Hiv |- *. rewrite ?map_app in Hiv |- *.
  cbn [map app] in Hiv |- *. apply in_app_or in Hiv. apply in_or_app.
  destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right].
  destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right].
  destruct (g_msg g) as [[p bs]|]; [right; exact Hiv| exact Hiv].
Qed.

(** gzrewind's result relation and post at runtime state [Σ']. *)
Definition rw_RA (f : option G) (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_api f 0 file r s' m' a0' /\ rw_shapeA r /\ errno_cellA m' /\ pot_keep f (fst r).

(** A rewound read handle keeps its mode; the potential's write-mode fields are not asked of it. *)
Lemma rw_pot : forall g : G, g_mode g = GZ_READ -> pot_keep (Some g) (Some (rw_gS g)).
Proof.
  intros g Er g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [unfold rw_gS, rw_res, rw_g0; destruct g; cbn; reflexivity|].
  intros Hw. rewrite Er in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw.
Qed.

Definition rw_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo
               ERRNO_IV [] (fun r => owned (fst r)) (rw_RA f file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** A success's handle, from its new head and z_stream cells and what was kept since the entry. *)
Lemma rw_close : forall (g : G) (s' : St) (m mF : mem) nxt inp outp start skip ni no ti to how eof past rst ao
    pad0 pad1 p1 p2,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  g_mode g = GZ_READ ->
  keeps bsegs (tail2_K (rw_gS g)) m mF ->
  (* skip cleared, junk / again in pad0's middle runs ([rw_pad0]) *)
  rw_cells bsegs mF (addr (g_self g))
    (gz_head 0 nxt 0 (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) 0
             (g_start g) 0 0 (g_level g) (g_strategy g) rst 0 0 0 0 (pad0_14 (rw_gS g) (rw_pad0 pad0)) pad1) ->
  rw_cells bsegs mF (addr (g_self g) + 136) (zs_head ni 0 ti no ao to p1 p2) -> errno_cellA mF ->
  rw_RA (Some g) (addr (g_self g)) (Some (rw_gS g), 0) s' mF (wz 0).
Proof.
  intros g s' m mF nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Er Kt Hhead Hzs HecF.
  split; [| split; [intros _ g0 E; injection E as <-; split; reflexivity| split; [exact HecF| exact (rw_pot g Er)]]].
  split; [split; [rewrite gzw_wz; reflexivity|]|].
  - split.
    + split; [reflexivity|].
      eapply (gz_rel_move2 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m mF g (rw_gS g) nxt inp
                outp (g_start g) 0 ni no ti to 0 0 0 rst ao (rw_pad0 pad0) pad1 p1 p2 Hmem Hz Hdisj Hrng);
        [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity| reflexivity| left; reflexivity| exact Kt| exact Hhead| exact Hzs| ].
      eapply (rw_fields g (set_msg None (rw_g0 g))); first [reflexivity | exact Er | exact Hfields].
    + intros g0 E. injection E as <-. split; [| split; [exact Hnz| exact Hhi]].
      apply (rw_ok g); first [exact Hgok | exact Er | reflexivity].
  - split; [cbn; lia|]. cbn [fst]. split.
    + eapply rw_step; first [reflexivity | exact Er | exact Hgok].
    + apply (rw_api g); first [exact Hapi | exact Er | reflexivity].
Qed.

(** ** The machine walk *)

(** The exit at 0x87fc4: the result into a0, ra and s0..s5 back, the frame popped, the return. *)
Lemma rwA_exit : forall (f : option G) (file : Z) (r : option G * Z) (Σ' : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s2' : St) (m m2 : mem) (lo : Z)
    (r0 t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (junk : word),
  env_A addr env cl_live cl_frames RT Σ' c s2' m2 (owned (fst r)) sp tp lo ->
  frame c s s2' m m2 sp ERRNO_IV ->
  rw_cells bsegs m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -64) ->
  rw_RA f file r s2' m2 a1 ->
  frm0 fc -> lo + 64 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 ->
  evt bsegs (rw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s2')
    (MS (mkR r0 (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 junk s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x886dc) fc None m2 (seg_rom bsegs)).
Proof.
  intros f file r Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s2' m m2 lo r0 t0 t1 t2 x0 x1 a0 a1
         a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 t3 t4 t5 t6 F fc junk Henv2 Hfr FR HART Hmi Hstk HR Hfc Hlo Hsp63.
  pose proof Hstk as (Hlo0 & _ & _).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 64) with 64 in Hsfr. replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv2) as Kenv2. clear Henv2.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hstk) as Kstk. clear Hstk.
  (* B twin: 11 steps (B 0x8873c ld s6,0(sp) restores s6 from the frame) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv2, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Kenv2|]. split; [exact Hfr|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi|].
    apply (stk_merge bsegs m2 lo (bv_unsigned sp + -64) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** NULL, a handle not reading, or a fatal error: -1, the handle unchanged. *)
Lemma rwA_wexit : forall (f : option G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 -> errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzrewind -> frm0 fc ->
  ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g ->
     negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = true) ->
  evt bsegs (rw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, -1) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x884a4 m).
Proof.
  intros f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hec Hlo Hfc HART Hcall Hapi Hnrw.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 64%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* B twin: B 0x88504 sd s6,0(sp), into A's junk slot *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rename m1 into m0.
  unfold keep in Kf, Kenv, KART, Kec.
  assert (Hec0 : errno_cellA m0).
  { apply (errno_munch m m0 _ Kec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I]. }
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -64) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned f)) m m0).
  { apply (disj_all_keeps bsegs _ _ m m0 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  destruct (Lown c s m m0 (owned f) sp tp lo Kenv) as [Henv0 Hfr0r].
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  { exact WM. }
  { assumption. }
  pose proof (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr0r (Z.le_refl _) (fun _ _ => I)) as Hfr0. clear Hfr0r.
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -64)) by exact Hst.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. if_lit.
    eapply (rwA_exit None 0 (None, -1) Σ).
    - split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    - exact Hfr0.
    - exact FR.
    - exact HART0.
    - assumption.
    - exact Hstk0.
    - split; [| split; [apply rw_shape_failA; reflexivity| split; [exact Hec0| apply pot_keep_refl]]].
      split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [cbn; lia| split; [apply gz_step_same; lia| intros g E; discriminate E]].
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
  rd Hacc m0 (addr (g_self g) + 24). rd Hacc m0 (addr (g_self g) + 120).
  hb (addr (g_self g) + 24). hb (addr (g_self g) + 120).
  specialize (Hnrw g eq_refl).
  (* li a1,-1; beqz a0: a handle *)
  zstep. zstep. br K.
  (* B twin: the UBSan handle-alignment arm (B 0x88510 and s6,a0,7; bnez s6 -> unimp 0x88748) *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m0 _ sp tp lo Henv0) as Fal;
    cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  (* the shadow base; the check on mode passes; the mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  - (* not reading: -1 *)
    eapply (rwA_exit (Some g) (addr (g_self g)) (Some g, -1) Σ).
    + split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    + exact Hfr0.
    + exact FR.
    + exact HART0.
    + assumption.
    + exact Hstk0.
    + split; [| split; [apply rw_shape_failA; reflexivity| split; [exact Hec0| apply pot_keep_refl]]].
      split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|].
      split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]].
    + exact Hfc.
    + lia.
    + unfold USTACK_TOP in Htop; lia.
  - (* reading: the check on err, then err is 0 or Z_BUF_ERROR, else -1 *)
    apply mod64_int_eq_l in K2; [|lia|lia].
    zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
    zstep. rewrite sx32_wz by lia.
    zstep. brf K4.
    1: { exfalso. apply mod64_int_eq_l in K4; [|lia|lia]. unfold GZ_READ, Z_OK, Z_BUF_ERROR in Hnrw.
         rewrite K2, K4 in Hnrw. cbv in Hnrw. discriminate Hnrw. }
    zstep. zstep. brf K5.
    2: { exfalso.
         assert (E5 : g_err g = -5)
           by first [ lia | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ].
         unfold GZ_READ, Z_OK, Z_BUF_ERROR in Hnrw. rewrite K2, E5 in Hnrw. cbv in Hnrw. discriminate Hnrw. }
    eapply (rwA_exit (Some g) (addr (g_self g)) (Some g, -1) Σ).
    + split; [exact Henv0| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
    + exact Hfr0.
    + exact FR.
    + exact HART0.
    + assumption.
    + exact Hstk0.
    + split; [| split; [apply rw_shape_failA; reflexivity| split; [exact Hec0| apply pot_keep_refl]]].
      split; [split; [rewrite gzw_wz; reflexivity| exact Hf0]|].
      split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]].
    + exact Hfc.
    + lia.
    + unfold USTACK_TOP in Htop; lia.
Qed.

(** At lseek's entry (ASan 0xc2878, the call at 0x87e78 returning to 0x87e7c): the machine state, and what the rest of
    the walk needs of memory [m1]. *)
Definition rw_at_l (g : G) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (junk : word) (a3 : word),
    ms = entry_st (wz 0x8856c) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120))
           (wz (addr (g_self g) + 24)) (wz (g_fd g)) (wz (g_start g)) (wz 0) a3 a4 a5 a6 a7 (wz 2147450880)
           (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz (addr (g_self g)))
           (wz ((addr (g_self g) + 24) ≫ 3 + 2147450880)) junk s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0xc7214 m1
    /\ env c s m1 (owned (Some g)) sp tp lo /\ frame c s s m m1 sp [] /\ mem_inv bsegs m1 /\ ART RT Σ m1
    /\ stk bsegs m1 lo (bv_unsigned sp + -64)
    /\ rw_cells bsegs m1 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ keeps bsegs (fp_of addr (owned (Some g))) m m1 /\ errno_cellA m1.

(** From gzrewind's entry to lseek's, for a reading handle without a fatal error. *)
Lemma rwA_w1 : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp skip how eof past rst : Z) (pad0 pad1 : list byte),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo -> a0 = wz (addr (g_self g)) -> errno_cellA m ->
  rw_cells bsegs m (addr (g_self g))
    (head_cells addr g nxt inp outp (g_start g) skip how eof past rst pad0 pad1) ->
  gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  lo <= bv_unsigned sp - stack_of FGzrewind -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  g_mode g = GZ_READ -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) ->
  evt bsegs (rw_at_l g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x884a4 m).
Proof.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ nxt inp outp skip how eof past rst pad0 pad1
         [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] Ha0 Hec Hhead Hgok Hnz Hhi Hlo HART Hcall Er Herr.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  unfold GZ_STATE_SIZE in Hhi.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_live_range RT AF Σ m _ _ HART Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hpe.
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 64%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 64 junk [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  (* B twin: B 0x88504 sd s6,0(sp), into A's junk slot *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rename m1 into m0.
  unfold keep in Khead, Kenv, KART, Kec.
  assert (Hec0 : errno_cellA m0).
  { apply (errno_munch m m0 _ Kec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I]. }
  assert (HART0 : ART RT Σ m0).
  { apply (af_frame RT AF Σ m m0 (bv_unsigned sp + -64) KART); [lia| |exact WM].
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
  assert (Hstk0 : stk bsegs m0 lo (bv_unsigned sp + -64)) by exact Hst. clear Hst.
  assert (HinA : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some g))))
    by (left; reflexivity).
  assert (Hhead0 : rw_cells bsegs m0 (addr (g_self g))
                     (head_cells addr g nxt inp outp (g_start g) skip how eof past rst pad0 pad1)).
  { apply (rw_cells_keeps _ m m0 _ _ (addr (g_self g)) (addr (g_self g) + GZ_STATE_SIZE) Hk0 HinA);
      [lia| |exact Khead].
    unfold head_cells. rewrite gz_head_size. change (Z.of_nat 128) with 128. unfold GZ_STATE_SIZE. lia. }
  clear Khead.
  pose proof (af_acc_live RT AF Σ m0 _ _ HART0 Hin) as (_ & Hacc).
  unfold GZ_STATE_SIZE in Hacc.
  pose proof (af_client_consts RT AF Σ m0 HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  rd Hacc m0 (addr (g_self g) + 24). rd Hacc m0 (addr (g_self g) + 120).
  rd Hacc m0 (addr (g_self g) + 28). rd Hacc m0 (addr (g_self g) + 80).
  hb (addr (g_self g) + 24). hb (addr (g_self g) + 120). hb (addr (g_self g) + 28). hb (addr (g_self g) + 80).
  unfold head_cells, gz_head in Hhead0.
  unfold GZ_READ in Er.
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m0 _ sp tp lo Henv0) as Fal;
    cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  destruct Herr as [Ee|Ee]; unfold Z_OK, Z_BUF_ERROR in Ee; rewrite Ee in Hhead0.
  (* li a1,-1; beqz a0: a handle *)
  all: zstep. all: zstep. all: br K.
  (* B twin: the UBSan handle-alignment arm (B 0x88510 and s6,a0,7; bnez s6 -> unimp 0x88748) *)
  all: zstep. all: zstep. all: brf KA; try (exfalso; rewrite land7_mod in KA; clear - KA Hal; lia).
  (* the shadow base; the check on mode passes; the mode is GZ_READ *)
  all: (zstep; zstep; zstep; zstep; zstep; zstep; zstep; zstep; first [if_lit | br K1]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; zstep; zstep; br K2).
  (* the check on err passes; err is 0, or Z_BUF_ERROR *)
  all: (zstep; zstep; zstep; zstep; zstep; first [if_lit | br K3]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: zstep. all: first [if_lit | br K4].
  2: (zstep; zstep; first [if_lit | br K5]).
  (* the checks on fd and start pass; lseek(fd, start, SEEK_SET) *)
  all: (zstep; zstep; zstep; zstep; zstep; first [if_lit | br K6]).
  (* B twin: B 0x88580 mv s4,a0 joins the start check; then lw a2,0(a1) (fd), ld a1,0(a0) (start) *)
  all: (zstep; zstep; zstep; zstep; zstep; zstep; first [if_lit | br K7]).
  all: zstep. all: rewrite sx32_wz by lia. all: zstep.
  all: (zstep; zstep; zstep).
  all: apply evt_done; do 3 eexists; split; [reflexivity|].
  all: split; [exact Henv0|]. all: split; [exact Hfr0|]. all: split; [assumption|].
  all: split; [exact HART0|]. all: split; [exact Hstk0|]. all: split; [exact FR| split; [exact Hk0| exact Hec0]].
Qed.

(** lseek's post, as its [call_contract_A] gives it back at gzrewind's call (with [rt_after_f]). *)
Definition rw_lpost (g : G) (s : St) (m1 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (r : Z + Z) (s' : St)
    (sp gp tp s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x8856c) (wz (bv_unsigned sp + -64)) gp tp
               (wz (addr (g_self g) + 120)) (wz (addr (g_self g) + 24)) (wz 2147450880)
               (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz (addr (g_self g)))
               (wz ((addr (g_self g) + 24) ≫ 3 + 2147450880)) s6 s7 s8 s9 s10 s11 c s m1 lo
               ERRNO_IV (fp_of addr (owned (Some g))) (fun _ => owned (Some g))
               (fun r _ m' a0' => match r with inl o => a0' = wz o /\ 0 <= o < 2 ^ 63 | inr _ => a0' = wz (-1) end
                                 /\ errno_cellA m')
               r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -64))) lo m1 (ms_mem ms').

(** lseek failed: -1, the handle unchanged. *)
Lemma rwA_w2f : forall (g : G) (e : Z) (Σ1 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m m1 : mem) (c : Cl) (s s' : St) (lo : Z)
    (junk : word) ms,
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  frame c s s m m1 sp [] -> keeps bsegs (fp_of addr (owned (Some g))) m m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  gzf s m (addr (g_self g)) (Some g) -> api_ok (Some g) ->
  lo + 64 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> 0x627000 <= lo ->
  rw_lpost g s m1 c lo Σ1 (inr e) s' sp gp tp junk s7 s8 s9 s10 s11 ms ->
  evt bsegs (rw_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
               (Some g, -1) s') ms.
Proof.
  intros g e Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s' lo junk ms
         Henv Htp Hfr1 Kt1 FR1 Hf Hapi Hlo Hsp63 Hseg [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (Hs64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs64 in Hstk2.
  change (ART RT Σ1 m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -64)) in Hstk2.
  replace (ret_pc (wz 558444)) with (wz 558444) by (apply bv_eq; vm_compute; reflexivity).
  destruct HR2 as [HR2 Hec2]. cbv iota in HR2. subst b0.
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs64; lia|].
    unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. cbn [cells_size csize Nat.add Z.of_nat] in Hx. lia. }
  pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 64) with 64 in Hsfr. replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (Lpop c s' m2 _ sp _ tp lo s m _ Henv2 Henv ltac:(rewrite Hs64; lia) ltac:(rewrite Hs64; exact Hsfr))
    as Henv3.
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))
                  (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs64; lia) (fun x H => H))). }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s' m m2 _ g Hf
                (proj1 (Hapi g eq_refl)) (keeps_trans bsegs _ _ _ _ Kt1 Hkp2)) as Hf2.
  zstep. zstep. first [if_lit | br K].
  eapply (rwA_exit (Some g) (addr (g_self g)) (Some g, -1) Σ1).
  - split; [exact Henv3| split; [exact Htp| split; [exact Hlive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]].
  - exact Hfr12.
  - exact FR2.
  - exact HART2.
  - exact Hmi2.
  - exact Hstk2.
  - split; [| split; [apply rw_shape_failA; reflexivity| split; [exact Hec2| apply pot_keep_refl]]].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf2]|].
    split; [cbn; lia| split; [apply gz_step_same; lia| exact Hapi]].
  - exact Hfc2.
  - lia.
  - exact Hsp63.
Qed.

(** At 0x87f3c (lseek gave the start back; x.have, eof, past, how and seek cleared; gz_error's inlined part next). *)
Definition rw_at3c (g : G) (s s' : St) (m : mem) (c : Cl) (lo : Z) (Σ1 : rts RT)
    (nxt inp outp skip rst : Z) (pad0 pad1 : list byte) (ni no ti to ao : Z) (p1 p2 : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms => exists (m3 : mem) (junk : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
                   (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR (wz 0x8856c) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120))
               (wz (addr (g_self g) + 24)) (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 (wz 2147450880)
               (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz (addr (g_self g)))
               (wz ((addr (g_self g) + 24) ≫ 3 + 2147450880)) junk s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz 0x88654) fc None m3 (seg_rom bsegs)
    /\ frm0 fc
    /\ env c s' m3 (owned (Some g)) sp tp lo /\ frame c s s' m m3 sp ERRNO_IV /\ mem_inv bsegs m3 /\ ART RT Σ1 m3
    /\ stk bsegs m3 lo (bv_unsigned sp + -64)
    /\ rw_cells bsegs m3 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    (* gz_reset also clears skip and sets junk -1 / again 0 (pad0's middle runs) *)
    /\ rw_cells bsegs m3 (addr (g_self g))
         (gz_head 0 nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
                  (g_direct g) 0 (g_start g) 0 0 (g_level g) (g_strategy g) rst 0 0 (g_err g) (msg_addr addr g)
                  (pad0_14 (rw_g0 g) (rw_pad0 pad0)) pad1)
    /\ rw_cells bsegs m3 (addr (g_self g) + 136) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
    /\ keeps bsegs (tail2_K (rw_gS g)) m m3
    /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ1)) (owned (Some g))
    /\ incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
    /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned (Some g)))%nat /\ errno_cellA m3.

(** lseek gave the start back: from 0x87e7c to 0x87f3c (gz_reset's stores before its gz_error). *)
Lemma rwA_w2 : forall (g : G) (o : Z) (Σ1 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m m1 : mem) (c : Cl) (s s' : St) (lo : Z)
    (junk : word) (nxt inp outp skip how eof past rst ni no ti to ao : Z) (pad0 pad1 p1 p2 : list byte) ms,
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  frame c s s m m1 sp [] -> keeps bsegs (fp_of addr (owned (Some g))) m m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m (addr (g_self g))
    (head_cells addr g nxt inp outp (g_start g) skip how eof past rst pad0 pad1) ->
  rw_cells bsegs m (addr (g_self g) + 136) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 -> g_mode g = GZ_READ ->
  lo + 64 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> rt_sp0 RT Σ1 - STACK_WIN <= lo ->
  rw_lpost g s m1 c lo Σ1 (inl o) s' sp gp tp junk s7 s8 s9 s10 s11 ms ->
  evt bsegs (rw_at3c g s s' m c lo Σ1 nxt inp outp skip rst pad0 pad1 ni no ti to ao p1 p2
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.
Proof.
  intros g o Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s' lo junk
         nxt inp outp skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 ms
         Henv Htp Hfr1 Kt1 FR1 Hhead Hzs Hdisj Hgok Hnz Hhi Er Hlo Hsp63 Hsp0 [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  unfold GZ_STATE_SIZE in Hhi.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (Hs64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & Hkp2 & HR2).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs64 in Hstk2.
  change (ART RT Σ1 m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -64)) in Hstk2.
  replace (ret_pc (wz 558444)) with (wz 558444) by (apply bv_eq; vm_compute; reflexivity).
  destruct HR2 as [HR2 Hec2]. cbv iota in HR2. destruct HR2 as [-> Ho].
  (* the frame, the head and the z_stream's public part survive the call *)
  assert (FR2 : rw_cells bsegs m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { apply (rw_cells_agree bsegs m1 m2 _ _ FR1). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hs64; lia|].
    pose proof (af_sp0_range RT AF Σ1 m2 HART2) as R0. unfold SEGTOP_A in R0.
    unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. cbn [cells_size csize Nat.add Z.of_nat] in Hx. lia. }
  pose proof (keeps_trans bsegs _ _ _ _ Kt1 Hkp2) as Kt12.
  assert (HinA : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some g))))
    by (left; reflexivity).
  assert (Hhead2 : rw_cells bsegs m2 (addr (g_self g))
                     (head_cells addr g nxt inp outp (g_start g) skip how eof past rst pad0 pad1)).
  { apply (rw_cells_keeps _ m m2 _ _ _ _ Kt12 HinA); [lia| |exact Hhead].
    unfold head_cells. rewrite gz_head_size. change (Z.of_nat 128) with 128. unfold GZ_STATE_SIZE. lia. }
  assert (Hzs2 : rw_cells bsegs m2 (addr (g_self g) + 136) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ _ _ Kt12 HinA); [lia| |exact Hzs].
    rewrite zs_head_size. unfold ZSTREAM_PUB, GZ_STATE_SIZE. cbn. lia. }
  clear Hhead Hzs.
  pose proof (stk_of_rw_cells bsegs _ _ _ FR2) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 64) with 64 in Hsfr. replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (Lpop c s' m2 _ sp _ tp lo s m _ Henv2 Henv ltac:(rewrite Hs64; lia) ltac:(rewrite Hs64; exact Hsfr))
    as Henv3.
  assert (Hfr12 : frame c s s' m m2 sp ERRNO_IV).
  { exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))
                  (Lmono _ _ _ _ _ sp _ ERRNO_IV ERRNO_IV Hfr2 ltac:(rewrite Hs64; lia) (fun x H => H))). }
  pose proof (rw_own_keeps2 g m m2 Kt12) as Kt2.
  clear Henv2 Hfr2 Hsfr FR1 Kt1 Hkp2 Kt12.
  (* the state block, live at Σ1 *)
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ1)) by (inversion Hlive2; assumption).
  pose proof (af_acc_live RT AF Σ1 m2 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ1 m2 _ _ HART2 Hin) as (Hp0 & Hpe & Hsg0).
  unfold GZ_STATE_SIZE in Hacc, Hpe. unfold STACK_WIN in Hsp0, Hpe.
  rd Hacc m2 (addr (g_self g)). clear Hacc.
  hb (addr (g_self g)). hb (addr (g_self g) + 24). hb (addr (g_self g) + 88). hb (addr (g_self g) + 92).
  hb (addr (g_self g) + 72). hb (addr (g_self g) + 68). hb (addr (g_self g) + 76). hb (addr (g_self g) + 112).
  (* pad0 is at least 16 bytes; its junk / again runs become word cells for the stores *)
  assert (L16 : (16 <= length pad0)%nat)
    by (eapply GzHead14.head_cells_pad0_len; unfold head_cells in Hhead2; exact Hhead2).
  unfold head_cells, gz_head in Hhead2. unfold GZ_READ in Er.
  lazymatch type of Hhead2 with
  | rw_cells bsegs ?mm ?A (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?c9 :: ?c10 :: ?c11 ::
                           CB 4 ?B :: ?c13 :: CB 4 ?C :: ?rest) =>
      apply (rwk_cb_c4 mm A [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11] (c13 :: CB 4 C :: rest) B
               ltac:(apply rwk_len4; [exact L16| lia])) in Hhead2;
      apply (rwk_cb_c4 mm A [c0; c1; c2; c3; c4; c5; c6; c7; c8; c9; c10; c11; C4 (le_bytes_to_word B); c13] rest C
               ltac:(apply rwk_len4; [exact L16| lia])) in Hhead2
  end.
  cbn [app] in Hhead2.
  pose proof (keep_intro _ Henv3) as Kenv3. clear Henv3.
  pose proof (keep_intro _ Hfr12) as Kfr12. clear Hfr12.
  pose proof (keep_intro _ HART2) as KART2. clear HART2.
  pose proof (keep_intro _ Hstk2) as Kstk2. clear Hstk2.
  pose proof (keep_intro _ FR2) as KFR2. clear FR2.
  pose proof (keep_intro _ Hzs2) as KZS2. clear Hzs2.
  pose proof (keep_intro _ Kt2) as KKt2. clear Kt2.
  pose proof (keep_intro _ Hlive2) as Klive2. clear Hlive2.
  pose proof (keep_intro _ Hec2) as KHec2. clear Hec2.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m2) as MU3.
  pose proof (wmono_refl bsegs m2) as WM3.
  (* li a1,-1; beq a0,a1: lseek did not fail *)
  zstep. zstep. brf K1.
  1: { exfalso. first [ lia | (change (2 ^ 64) with 18446744073709551616 in *; Z.div_mod_to_equations; lia) ]. }
  (* mv a0,s4; the check on x.have passes; x.have := 0 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K2].
  zs0.
  (* past := 0 comes before the mode re-read *)
  rd_now Σ1 m2 (addr (g_self g)) 136 KART2 Hin (addr (g_self g) + 92).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K6].
  zs0.
  (* the check on mode passes; the mode, again GZ_READ *)
  rd_now Σ1 m2 (addr (g_self g)) 136 KART2 Hin (addr (g_self g) + 24).
  zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. br K4.
  (* eof := 0 *)
  rd_now Σ1 m2 (addr (g_self g)) 136 KART2 Hin (addr (g_self g) + 88).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zs0.
  (* how := LOOK (0) *)
  rd_now Σ1 m2 (addr (g_self g)) 136 KART2 Hin (addr (g_self g) + 72).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K7].
  zs0.
  (* junk := -1 (li a2,-1; sw a2,0(a1); j) *)
  rd_now Σ1 m2 (addr (g_self g)) 136 KART2 Hin (addr (g_self g) + 68).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K9].
  zstep. zs0. zstep.
  (* again := 0 *)
  rd_now Σ1 m2 (addr (g_self g)) 136 KART2 Hin (addr (g_self g) + 76).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K10].
  zs0.
  (* skip := 0 (8 bytes; the ghost seek follows) *)
  rd_now Σ1 m2 (addr (g_self g)) 136 KART2 Hin (addr (g_self g) + 112).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K8].
  zs0.
  unfold keep in Kenv3, Kfr12, KART2, Kstk2, KFR2, KZS2, KKt2, Klive2, KHec2.
  lazymatch goal with Hm : mem_inv bsegs ?m3, MU : munch _ m2 ?m3, WM : wmono bsegs m2 ?m3 |- _ =>
    destruct (Lown c s' m2 m3 (owned (Some g)) sp tp lo Kenv3
                ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                      unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                      destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                WM Hm) as [Henv4 Hfr4];
    apply evt_done; do 18 eexists; split; [reflexivity|];
    split; [exact Hfc2|];
    split; [exact Henv4|]; split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr12 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr4 (Z.le_refl _) (fun _ _ => I)))|]; split; [exact Hm|];
    split; [exact (art_live_store RT AF Σ1 m2 m3 (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g)) (addr (g_self g) + 136) KART2 Hin
                     ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM)|];
    split; [eapply (stk_transport_disjoint bsegs); [exact Kstk2| exact MU| exact WM|];
            cbn [disjoint_from]; split; [lia| exact I]|];
    split; [apply (rw_cells_agree bsegs m2 m3 _ _ KFR2); intros x Hx; apply MU; cbn [outside];
            split; [lia| exact I]|];
    (* the word cells at 68 / 76 laid back as pad0's runs ([rwA_head14]) *)
    split; [eapply (rwA_head14 _ _ g (rw_g0 g)); [exact L16| exact Er| reflexivity| reflexivity| eassumption]|];
    split; [apply (rw_cells_agree bsegs m2 m3 _ _ KZS2); intros x Hx; apply MU; cbn [outside];
            split; [lia| exact I]|];
    split; [exact (keeps_trans bsegs _ _ _ _ KKt2
                     (rw_kst g 136 m2 m3 ltac:(unfold GZ_OFF_STRM, ZSTREAM_PUB; lia) (rw_incl g) Hdisj MU WM))|];
    split; [exact Klive2| split; [exact Hcl2| split; [exact Hcf2| split; [exact Hbd2|]]]];
    apply (errno_munch m2 m3 _ KHec2 MU WM); cbn [disjoint_from]; split; [unfold TP_A, SEGTOP_A, GZ_STATE_SIZE in *; lia| exact I]
  end.
Qed.

(** From 0x87f3c with no message: err, x.pos and avail_in cleared (each store behind its check), then the exit. *)
Lemma rwA_wnomsg : forall (g : G) (Σ1 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (c : Cl) (s s' : St) (lo : Z)
    (nxt inp outp skip ni no ti to rst ao how eof past : Z) (pad0 pad1 p1 p2 : list byte) ms,
  tp = wz TP_A ->
  gz_fields addr g inp outp nxt (g_start g) skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  g_mode g = GZ_READ -> g_msg g = None -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) ->
  lo + 64 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> rt_sp0 RT Σ1 - STACK_WIN <= lo ->
  rw_at3c g s s' m c lo Σ1 nxt inp outp skip rst pad0 pad1 ni no ti to ao p1 p2
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms ->
  evt bsegs (rw_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
               (Some (rw_gS g), 0) s') ms.
Proof.
  intros g Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s s' lo
         nxt inp outp skip ni no ti to rst ao how eof past pad0 pad1 p1 p2 ms
         Htp Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Er Em Herr Hlo Hsp63 Hsp0
         (m3 & junk & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc &
          Henv3 & Hfr3 & Hmi3 & HART3 & Hstk3 & FR3 & Hhead3 & Hzs3 & Kt3 & Hlive3 & Hcl3 & Hcf3 & Hbd3 & Hec3).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  unfold GZ_STATE_SIZE in Hhi.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ1)) by (inversion Hlive3; assumption).
  pose proof (af_acc_live RT AF Σ1 m3 _ _ HART3 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ1 m3 _ _ HART3 Hin) as (Hp0 & Hpe & Hsg0).
  unfold GZ_STATE_SIZE in Hacc, Hpe. unfold STACK_WIN in Hsp0, Hpe.
  rd Hacc m3 (addr (g_self g) + 128). rd Hacc m3 (addr (g_self g) + 120). clear Hacc.
  hb (addr (g_self g) + 128). hb (addr (g_self g) + 120). hb (addr (g_self g) + 16). hb (addr (g_self g) + 144).
  unfold gz_head, msg_addr in Hhead3. rewrite Em in Hhead3. cbv beta iota in Hhead3.
  unfold zs_head in Hzs3.
  pose proof (keep_intro _ Henv3) as Kenv3. clear Henv3.
  pose proof (keep_intro _ Hfr3) as Kfr3. clear Hfr3.
  pose proof (keep_intro _ HART3) as KART3. clear HART3.
  pose proof (keep_intro _ Hstk3) as Kstk3. clear Hstk3.
  pose proof (keep_intro _ FR3) as KFR3. clear FR3.
  pose proof (keep_intro _ Kt3) as KKt3. clear Kt3.
  pose proof (keep_intro _ Hlive3) as Klive3. clear Hlive3.
  pose proof (keep_intro _ Hec3) as KHec3. clear Hec3.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m3) as MU4.
  pose proof (wmono_refl bsegs m3) as WM4.
  (* the check on msg passes; msg is NULL: to 0x87f84 *)
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. zstep. first [if_lit | br K2].
  (* the check on err passes; err := 0 *)
  zstep. zstep. first [if_lit | br K3].
  zs0.
  (* x.pos := 0 *)
  rd_now Σ1 m3 (addr (g_self g)) 184 KART3 Hin (addr (g_self g) + 16).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K4].
  zs0.
  (* avail_in := 0; the result 0 *)
  rd_now Σ1 m3 (addr (g_self g)) 184 KART3 Hin (addr (g_self g) + 144).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. zs0.
  unfold keep in Kenv3, Kfr3, KART3, Kstk3, KFR3, KKt3, Klive3, KHec3.
  lazymatch goal with Hm : mem_inv bsegs ?m4, MU : munch _ m3 ?m4, WM : wmono bsegs m3 ?m4 |- _ =>
    destruct (Lown c s' m3 m4 (owned (Some g)) sp tp lo Kenv3
                ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                      unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                      destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                WM Hm) as [Henv4 Hfr4];
    assert (Hec4 : errno_cellA m4)
      by (apply (errno_munch m3 m4 _ KHec3 MU WM); cbn [disjoint_from]; split; [unfold TP_A, SEGTOP_A, GZ_STATE_SIZE in *; lia| exact I]);
    eapply (rwA_exit (Some g) (addr (g_self g)) (Some (rw_gS g), 0) Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
              s11 c s s' m m4 lo);
    [ cbn [fst]; rewrite (rw_owned_none g Em);
      split; [exact Henv4| split; [exact Htp| split; [exact Klive3| split; [exact Hcl3| split; [exact Hcf3| exact Hbd3]]]]]
    | exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr3 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr4 (Z.le_refl _) (fun _ _ => I)))
    | apply (rw_cells_agree bsegs m3 m4 _ _ KFR3); intros x Hx; apply MU; cbn [outside]; split; [lia| exact I]
    | exact (art_live_store RT AF Σ1 m3 m4 (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g)) (addr (g_self g) + 184) KART3 Hin
               ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MU WM)
    | exact Hm
    | eapply (stk_transport_disjoint bsegs); [exact Kstk3| exact MU| exact WM|];
      cbn [disjoint_from]; split; [lia| exact I]
    | rewrite ?(rw_pad_gS g) in *; eapply (rw_close g s' m m4); try eassumption;
      first [ exact (keeps_trans bsegs _ _ _ _ KKt3
                       (rw_kst g 184 m3 m4 ltac:(unfold GZ_OFF_STRM, ZSTREAM_PUB; lia) (rw_incl g) Hdisj MU WM))
            | rewrite Er; assumption
            | unfold zs_head; assumption ]
    | exact Hfc
    | lia
    | exact Hsp63 ]
  end.
Qed.

(** At free's entry (ASan 0x5878c, the call at 0x87f70 returning to 0x87f74). *)
Definition rw_fentry (g : G) (p : ptr) (sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m3 : mem) : machine_state -> Prop :=
  fun ms => exists a1 a2 a3 : word,
    ms = entry_st (wz 0x8868c) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120))
           (wz (addr (g_self g) + 128)) (wz (addr p)) a1 a2 a3 a4 a5 a6 a7 (wz 2147450880)
           (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz (addr (g_self g)))
           (wz ((addr (g_self g) + 128) ≫ 3 + 2147450880)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc 0x58a6c m3.

(** From 0x87f3c with a message (err 0 or Z_BUF_ERROR, so not Z_MEM_ERROR) to free's entry. *)
Lemma rwA_w3 : forall (g : G) (p : ptr) (bs : list Z) (Σ1 : rts RT)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m3 : mem) (nxt inp outp skip rst : Z) (pad0 pad1 : list byte),
  ART RT Σ1 m3 -> In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ1) ->
  rw_cells bsegs m3 (addr (g_self g))
    (gz_head 0 nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
             (g_direct g) 0 (g_start g) 0 0 (g_level g) (g_strategy g) rst 0 0 (g_err g) (msg_addr addr g)
             (pad0_14 (rw_g0 g) (rw_pad0 pad0)) pad1) ->
  gz_ok g -> g_msg g = Some (p, bs) -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> 0 < addr p < 2 ^ 63 ->
  evt bsegs (rw_fentry g p sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m3)
    (MS (mkR (wz 0x8856c) (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz (addr (g_self g) + 120))
             (wz (addr (g_self g) + 24)) (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 (wz 2147450880)
             (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz (addr (g_self g)))
             (wz ((addr (g_self g) + 24) ≫ 3 + 2147450880)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x88654) fc None m3 (seg_rom bsegs)).
Proof.
  intros g p bs Σ1 sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m3
         nxt inp outp skip rst pad0 pad1 HART Hin Hhead Hgok Em Herr Hp.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof (af_acc_live RT AF Σ1 m3 _ _ HART Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ1 m3 _ _ HART Hin) as (Hp0 & Hpe & _).
  pose proof (af_sp0_range RT AF Σ1 m3 HART) as Hsp0r. unfold SEGTOP_A, STACK_WIN, USTACK_TOP in Hsp0r.
  unfold GZ_STATE_SIZE in Hacc, Hpe. unfold STACK_WIN in Hpe.
  rd Hacc m3 (addr (g_self g) + 128). rd Hacc m3 (addr (g_self g) + 120). clear Hacc.
  hb (addr (g_self g) + 128). hb (addr (g_self g) + 120).
  unfold gz_head, msg_addr in Hhead. rewrite Em in Hhead. cbv beta iota in Hhead.
  destruct Herr as [Ee|Ee]; unfold Z_OK, Z_BUF_ERROR in Ee; rewrite Ee in Hhead.
  (* the check on msg passes; msg is not NULL *)
  all: (zstep; zstep; zstep; zstep; zstep; first [if_lit | br K1]).
  all: zstep. all: zstep. all: br K2.
  (* the check on err passes; err is not Z_MEM_ERROR *)
  all: (zstep; zstep; first [if_lit | br K3]).
  all: zstep. all: rewrite sx32_wz by lia.
  all: (zstep; zstep; first [if_lit | br K4]).
  (* mv a0,a1; jal free *)
  all: zstep. all: zstep.
  all: apply evt_done; do 3 eexists; reflexivity.
Qed.

(** free's post, as its [call_contract_Au] gives it back at gzrewind's call. *)
Definition rw_fpost (g : G) (s : St) (m3 : mem) (c : Cl) (lo : Z) (Σ' : rts RT) (r : unit) (s' : St)
    (sp gp tp s6 s7 s8 s9 s10 s11 : word) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame (wz 0x8868c) (wz (bv_unsigned sp + -64)) gp tp
               (wz (addr (g_self g) + 120)) (wz (addr (g_self g) + 128)) (wz 2147450880)
               (wz ((addr (g_self g) + 120) ≫ 3 + 2147450880)) (wz (addr (g_self g)))
               (wz ((addr (g_self g) + 128) ≫ 3 + 2147450880)) s6 s7 s8 s9 s10 s11 c s m3 lo
               [] (fp_of addr (rw_O1 g ++ z_allocs dblocks iblocks g)) (fun _ => rw_O1 g ++ z_allocs dblocks iblocks g)
               (fun _ _ _ _ => True) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -64))) lo m3 (ms_mem ms').

(** From free's return (0x87f74): msg, err, x.pos and avail_in cleared (each store behind its check), then the exit. *)
Lemma rwA_w4 : forall (g : G) (p : ptr) (bs : list Z) (r : unit) (Σ2 : rts RT)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m m3 : mem) (c : Cl) (s s' s'' : St) (lo : Z)
    (junk : word) (nxt inp outp skip ni no ti to rst ao how eof past : Z) (pad0 pad1 p1 p2 : list byte) ms,
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A ->
  frame c s s' m m3 sp ERRNO_IV ->
  rw_cells bsegs m3 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m3 (addr (g_self g))
    (gz_head 0 nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
             (g_direct g) 0 (g_start g) 0 0 (g_level g) (g_strategy g) rst 0 0 (g_err g) (msg_addr addr g)
             (pad0_14 (rw_g0 g) (rw_pad0 pad0)) pad1) ->
  rw_cells bsegs m3 (addr (g_self g) + 136) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  keeps bsegs (tail2_K (rw_gS g)) m m3 ->
  gz_fields addr g inp outp nxt (g_start g) skip ni no how eof past rst ao ->
  gz_mem bsegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate bsegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  g_mode g = GZ_READ -> g_msg g = Some (p, bs) ->
  lo + 64 <= bv_unsigned sp -> bv_unsigned sp < 2 ^ 63 -> rt_sp0 RT Σ2 - STACK_WIN <= lo -> errno_cellA m3 ->
  rw_fpost g s' m3 c lo Σ2 r s'' sp gp tp junk s7 s8 s9 s10 s11 ms ->
  evt bsegs (rw_post Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
               (Some (rw_gS g), 0) s'') ms.
Proof.
  intros g p bs r Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m3 c s s' s'' lo junk
         nxt inp outp skip ni no ti to rst ao how eof past pad0 pad1 p1 p2 ms
         Henv Htp Hfr3 FR3 Hhead3 Hzs3 Kt3 Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi Er Em Hlo Hsp63 Hsp0 Hec3
         [Hpost Haft].
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  unfold GZ_STATE_SIZE in Hhi.
  destruct (rw_owned_some g p bs Em) as [EOg EO3].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (Hs64 : bv_unsigned (wz (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m4 &
                     -> & Hfc2 & [Henv2 [_ [Hlive2 [Hcl2 [Hcf2 Hbd2]]]]] & Hfr2 & Hkp2 & _).
  pose proof (rw_errno_frame _ _ _ _ _ _ Hfr2 Hec3) as Hec4.
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Hs64 in Hstk2.
  change (ART RT Σ2 m4) in HART2. change (mem_inv bsegs m4) in Hmi2.
  change (stk bsegs m4 lo (bv_unsigned sp + -64)) in Hstk2.
  cbv beta in Henv2, Hlive2, Hbd2. rewrite <- EO3 in Henv2, Hlive2, Hkp2, Hbd2.
  replace (ret_pc (wz 558732)) with (wz 558732) by (apply bv_eq; vm_compute; reflexivity).
  (* the frame, the head and the z_stream's public part survive the call *)
  assert (FR4 : rw_cells bsegs m4 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  { abstract (apply (rw_cells_agree bsegs m3 m4 _ _ FR3); intros x Hx; eapply Labove;
              [exact Hfr2| rewrite Hs64; lia| exact I]). }
  pose proof (rw_self_in (rw_gS g)) as HinA. rewrite rw_gS_self in HinA.
  assert (Hhead4 : rw_cells bsegs m4 (addr (g_self g))
    (gz_head 0 nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
             (g_direct g) 0 (g_start g) 0 0 (g_level g) (g_strategy g) rst 0 0 (g_err g) (msg_addr addr g)
             (pad0_14 (rw_g0 g) (rw_pad0 pad0)) pad1)).
  { abstract (apply (rw_cells_keeps _ m3 m4 _ _ _ _ Hkp2 HinA); [lia| |exact Hhead3];
              rewrite gz_head_size; change (Z.of_nat 128) with 128; unfold GZ_STATE_SIZE; lia). }
  assert (Hzs4 : rw_cells bsegs m4 (addr (g_self g) + 136) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { abstract (apply (rw_cells_keeps _ m3 m4 _ _ _ _ Hkp2 HinA); [lia| |exact Hzs3];
              rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; cbn; lia). }
  clear Hhead3 Hzs3.
  assert (Kt4 : keeps bsegs (tail2_K (rw_gS g)) m m4).
  { abstract (exact (keeps_trans bsegs _ _ _ _ Kt3 (rw_own_keeps (rw_gS g) m3 m4 Hkp2))). }
  assert (Hsfr : stk bsegs m4 (bv_unsigned sp + -64) (bv_unsigned sp)).
  { abstract (pose proof (stk_of_rw_cells bsegs _ _ _ FR4) as Hsfr; cbn [cells_size csize Nat.add Z.of_nat] in Hsfr;
              change (Z.of_nat 64) with 64 in Hsfr; replace (bv_unsigned sp + -64 + 64) with (bv_unsigned sp) in Hsfr
              by lia; exact Hsfr). }
  assert (Henv5 : env c s'' m4 (owned (Some (rw_gS g))) sp tp lo).
  { abstract (exact (Lpop c s'' m4 _ sp _ tp lo s m _ Henv2 Henv ltac:(rewrite Hs64; lia)
                       ltac:(rewrite Hs64; exact Hsfr))). }
  assert (Hfr34 : frame c s s'' m m4 sp ERRNO_IV).
  { abstract (exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr3 (Lmono _ _ _ _ _ sp _ [] ERRNO_IV Hfr2 ltac:(rewrite Hs64; lia)
                                                      (fun _ _ => I)))). }
  clear Henv2 Hfr2 Hsfr FR3 Kt3 Hkp2.
  (* the state block, live at Σ2 *)
  pose proof (rw_self_live Σ2 (rw_gS g) Hlive2) as Hin. rewrite rw_gS_self in Hin.
  pose proof (af_acc_live RT AF Σ2 m4 _ _ HART2 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ2 m4 _ _ HART2 Hin) as (Hp0 & Hpe & Hsg0).
  unfold GZ_STATE_SIZE in Hacc, Hpe. unfold STACK_WIN in Hsp0, Hpe.
  rd Hacc m4 (addr (g_self g) + 128). clear Hacc.
  hb (addr (g_self g) + 128). hb (addr (g_self g) + 120). hb (addr (g_self g) + 16). hb (addr (g_self g) + 144).
  unfold gz_head, msg_addr in Hhead4. rewrite Em in Hhead4. cbv beta iota in Hhead4.
  unfold zs_head in Hzs4.
  pose proof (keep_intro _ Henv5) as Kenv5. clear Henv5.
  pose proof (keep_intro _ Hfr34) as Kfr34. clear Hfr34.
  pose proof (keep_intro _ HART2) as KART2. clear HART2.
  pose proof (keep_intro _ Hstk2) as Kstk2. clear Hstk2.
  pose proof (keep_intro _ FR4) as KFR4. clear FR4.
  pose proof (keep_intro _ Kt4) as KKt4. clear Kt4.
  pose proof (keep_intro _ Hlive2) as Klive2. clear Hlive2.
  pose proof (keep_intro _ Hec4) as KHec4. clear Hec4.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 184)] m4) as MU5.
  pose proof (wmono_refl bsegs m4) as WM5.
  (* mv a0,s4; the check on msg passes; msg := NULL *)
  zstep. zstep. zstep. first [if_lit | br K1].
  zs0.
  (* the check on err passes; err := 0 *)
  rd_now Σ2 m4 (addr (g_self g)) 184 KART2 Hin (addr (g_self g) + 120).
  zstep. zstep. first [if_lit | br K2].
  zs0.
  (* x.pos := 0 *)
  rd_now Σ2 m4 (addr (g_self g)) 184 KART2 Hin (addr (g_self g) + 16).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zs0.
  (* avail_in := 0; the result 0 *)
  rd_now Σ2 m4 (addr (g_self g)) 184 KART2 Hin (addr (g_self g) + 144).
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K4].
  zstep. zs0.
  unfold keep in Kenv5, Kfr34, KART2, Kstk2, KFR4, KKt4, Klive2, KHec4.
  lazymatch goal with Hm : mem_inv bsegs ?m5, MU : munch _ m4 ?m5, WM : wmono bsegs m4 ?m5 |- _ =>
    rename Hm into Hmi5; rename MU into MUf; rename WM into WMf; rename m5 into mF
  end.
  destruct (Lown c s'' m4 mF (owned (Some (rw_gS g))) sp tp lo Kenv5
              (munch_weaken _ _ _ _ (rw_own_sub g (rw_gS g) lo (bv_unsigned sp) (rw_gS_self g)) MUf) WMf Hmi5)
    as [Henv6 Hfr6].
  assert (HecF : errno_cellA mF)
    by (apply (errno_munch m4 mF _ KHec4 MUf WMf); cbn [disjoint_from]; split; [unfold TP_A, SEGTOP_A, GZ_STATE_SIZE in *; lia| exact I]).
  assert (HRA : rw_RA (Some g) (addr (g_self g)) (Some (rw_gS g), 0) s'' mF (wz 0)).
  { abstract (rewrite ?(rw_pad_gS g) in *; eapply (rw_close g s'' m mF); try eassumption;
              first [ exact (keeps_trans bsegs _ _ _ _ KKt4
                               (rw_kst g 184 m4 mF ltac:(unfold GZ_OFF_STRM, ZSTREAM_PUB; lia) (rw_incl g) Hdisj MUf WMf))
                    | unfold zs_head; assumption ]). }
  assert (HARTf : ART RT Σ2 mF).
  { abstract (exact (art_live_store RT AF Σ2 m4 mF (addr (g_self g)) GZ_STATE_SIZE (addr (g_self g))
                       (addr (g_self g) + 184) KART2 Hin ltac:(lia) ltac:(unfold GZ_STATE_SIZE; lia) MUf WMf)). }
  assert (Hstkf : stk bsegs mF lo (bv_unsigned sp + -64)).
  { abstract (eapply (stk_transport_disjoint bsegs); [exact Kstk2| exact MUf| exact WMf|];
              cbn [disjoint_from]; split; [lia| exact I]). }
  assert (Henvf : env_A addr env cl_live cl_frames RT Σ2 c s'' mF (owned (fst (Some (rw_gS g), 0))) sp tp lo).
  { abstract (cbn [fst]; split; [exact Henv6| split; [exact Htp| split; [exact Klive2| split; [exact Hcl2| split; [exact Hcf2| exact Hbd2]]]]]). }
  eapply (rwA_exit (Some g) (addr (g_self g)) (Some (rw_gS g), 0) Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
            s11 c s s'' m mF lo).
  - exact Henvf.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Kfr34 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I))).
  - apply (rw_cells_agree bsegs m4 mF _ _ KFR4). intros x Hx. apply MUf. cbn [outside]. split; [lia| exact I].
  - exact HARTf.
  - exact Hmi5.
  - exact Hstkf.
  - exact HRA.
  - exact Hfc2.
  - lia.
  - exact Hsp63.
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

Theorem gzrewind_x_okA : gzrewind_x_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                           env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  unfold gzrewind_x_stmtA, gz_contract_A, call_contract_A. intros f file Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hat _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hat as [Hat Hec].
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Hsp63 : bv_unsigned sp < 2 ^ 63) by (unfold USTACK_TOP in Htop; lia).
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  assert (Esp16 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) mod 16 = 0).
  { rewrite Esp. replace (bv_unsigned sp + -64) with (bv_unsigned sp + (-4) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  unfold gzrewind.
  assert (Hexit : (forall g, f = Some g ->
                     negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = true) ->
                  implMA bsegs node nstep obsF (gret gops (f, -1)) s
                    (fun r s' cf' => exists Σ' : rts RT,
                       ASTA RT Σ' (fun _ => True)
                         (rw_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r s') cf'
                       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGzrewind <= rt_credit RT Σ'
                       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
                       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzrewind)%nat
                       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f) (owned (fst r))) cf).
  { intros Hn. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (rw_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, -1) s) cf Hms HAp).
    - intros ms <-. exact (rwA_wexit f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                             s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hfc HART Hcall Hapi Hn).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')| split; [reflexivity| split; [lia| split; [reflexivity| split; [reflexivity|
        split; [lia| exact (live_keep_refl _ _ _)]]]]]]. }
  destruct f as [g|]; [| apply Hexit; intros g E; discriminate E].
  apply implMA_gbind. unfold gzrewind_st.
  destruct (negb (g_mode g =? GZ_READ) || negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Hfail.
  { apply implMA_gret. cbv beta iota. apply Hexit. intros g' E. injection E as <-. exact Hfail. }
  apply orb_false_iff in Hfail. destruct Hfail as [Hmd Herr].
  apply negb_false_iff in Hmd, Herr. apply Z.eqb_eq in Hmd. rename Hmd into Er.
  assert (Herr2 : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR)
    by (apply orb_true_iff in Herr; destruct Herr as [E|E]; apply Z.eqb_eq in E; [left| right]; exact E).
  clear Herr.
  destruct Hat as [Hf Ha0]. pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & Hf4 & _). destruct (Hf4 Er) as (Est & _ & _ & _). clear Hf4. subst start.
  unfold zs_head, GZ_OFF_STRM in Hzs. fold (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) in Hzs.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  (* to lseek's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (rw_at_l g s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc) cf Hms HAp).
  { intros ms <-. exact (rwA_w1 g ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                           t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp skip how eof past rst pad0 pad1
                           Henv Ha0 Hec Hhead Hgok Hnz Hhi Hlo HART Hcall Er Herr2). }
  intros ms1 c1 (m1 & junk & a3' & -> & Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & FR1 & Kt1 & Hec1) HA1.
  (* lseek(fd, start, SEEK_SET) *)
  rewrite (gbind_mbind _ _ (c_lseek gops (g_fd g) (g_start g) SEEK_SET)).
  pose proof (Hlseek (owned (Some g)) (g_fd g) (g_start g) SEEK_SET) as HL. rewrite Hcpc_l in HL.
  pose proof (Lpush c s m1 m1 (owned (Some g)) sp (wz (bv_unsigned sp + -64)) tp lo Henv1 ltac:(rewrite Esp; lia)
                (munch_refl _ m1) (wmono_refl bsegs m1) Hmi1) as Henv1p.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA1.
  - apply HL; unfold in_int, SEEK_SET; lia.
  - split; [exact Henv1p| split; [exact Htp| split; [exact Hlive| split; [exact Hcl| split; [exact Hcf| exact Hbd]]]]].
  - split; [rewrite gzw_wz; reflexivity| split; [rewrite gzw_wz; reflexivity| split; [reflexivity| exact Hec1]]].
  - constructor.
  - rewrite Esp. lia.
  - exact Esp16.
  - exact Hfc.
  - exact (pin_fdfs_only PMc (cfg_model cf) Hfd).
  - exact (pin_mat_stable PMc (cfg_model cf) Hms).
  - exact HART1.
  - split; [rewrite Esp; exact Hstk1|]. split; [exact Hsp0|]. split; [rewrite Esp; unfold RT_STACK; lia|].
    split; [rewrite Esp; lia| exact Esp16].
  - rewrite Esp. lia.
  - lia.
  - lia.
  - lia.
  - intros r s' cf' (Σ1 & HA2 & Hfr' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
    (* lseek's return carries no model predicate: re-pin there *)
    pose proof (asta_pin RT Σ1 _ _ cf' HA2) as HA2'. clear HA2.
    destruct r as [o|e]; cbv beta iota.
    + (* lseek gave the start back: gz_reset *)
      apply implMA_gbind. unfold gz_reset. cbv zeta.
      replace (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ) with true by (cbn; rewrite Er; reflexivity). cbv iota.
      change (set_skip14 0 (set_again 0 (set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g)))))))
        with (rw_g0 g).
      apply implMA_gbind. unfold gz_error.
      replace (g_msg (rw_g0 g)) with (g_msg g) by reflexivity.
      apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf') _
               (rw_at3c g s s' m c lo Σ1 nxt inp outp skip rst pad0 pad1 ni no ti to ao p1 p2
                  ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) cf' mat_stable_true HA2').
      { intros ms Hms'. exact (rwA_w2 g o Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s' lo junk
                                 nxt inp outp skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 ms
                                 Henv0 Htp Hfr1 Kt1 FR1 Hhead Hzs Hdisj Hgok Hnz Hhi Er ltac:(lia) Hsp63
                                 ltac:(rewrite Hsp0'; exact Hsp0) Hms'). }
      intros ms3 c3 H3c HA3.
      destruct (g_msg g) as [[p bs]|] eqn:Em.
      * (* a message: freed (err is 0 or Z_BUF_ERROR, never Z_MEM_ERROR), then dropped *)
        pose proof (msg_addr_pos addr dblocks iblocks g p bs Hrng Em) as Hp.
        replace (negb (g_err (rw_g0 g) =? Z_MEM_ERROR))
          with true
          by (cbn; symmetry; apply negb_true_iff, Z.eqb_neq; destruct Herr2 as [E|E]; rewrite E;
              unfold Z_OK, Z_BUF_ERROR, Z_MEM_ERROR; lia).
        cbv beta iota.
        apply implMA_gbind.
        destruct H3c as (m3 & junk3 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 &
                         -> & Hfc2 & Henv3 & Hfr3 & Hmi3 & HART3 & Hstk3 & FR3 & Hhead3 & Hzs3 & Kt3 & Hlive3 &
                         Hcl3 & Hcf3 & Hbd3 & Hec3).
        assert (Hin3 : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ1)) by (inversion Hlive3; assumption).
        pose proof (af_live_range RT AF Σ1 m3 _ _ HART3 Hin3) as (Hp0 & Hpe & _).
        unfold GZ_STATE_SIZE in Hpe.
        apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf') _
                 (rw_fentry g p sp gp tp u0 u1 u2 b4 b5 b6 b7 junk3 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m3) c3
                 mat_stable_true HA3).
        { intros ms <-. exact (rwA_w3 g p bs Σ1 sp gp tp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 junk3 s7 s8 s9 s10 s11 u3 u4 u5 u6
                                 F2 fc2 m3 nxt inp outp skip rst pad0 pad1 HART3 Hin3 Hhead3 Hgok Em Herr2 Hp). }
        intros ms4 c4 (a1'' & a2'' & a3'' & ->) HA4.
        rewrite (gbind_mbind _ _ (gfree gops (Some p))).
        pose proof (Hfree (rw_O1 g) (z_allocs dblocks iblocks g) p (zlen bs + 1)) as HF. rewrite Hcpc_f in HF.
        destruct (rw_owned_some g p bs Em) as [EOg EO3].
        pose proof (Lpush c s' m3 m3 (owned (Some g)) sp (wz (bv_unsigned sp + -64)) tp lo Henv3
                      ltac:(rewrite Esp; lia) (munch_refl _ m3) (wmono_refl bsegs m3) Hmi3) as Henv3p.
        rewrite EOg in Henv3p.
        eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
        17: exact HA4.
        -- exact HF.
        -- apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact rw_site|].
           left. rewrite !unsigned_lit by lia. lia.
        -- split; [exact Henv3p| split; [exact Htp| split; [rewrite <- EOg; exact Hlive3| split; [exact Hcl3| split; [exact Hcf3| rewrite <- EOg; exact Hbd3]]]]].
        -- reflexivity.
        -- constructor.
        -- rewrite Esp. lia.
        -- exact Esp16.
        -- exact Hfc2.
        -- exact (pin_fdfs_only (fun _ => True) (cfg_model cf') fdfs_only_true).
        -- exact (pin_mat_stable (fun _ => True) (cfg_model cf') mat_stable_true).
        -- exact HART3.
        -- split; [rewrite Esp; exact Hstk3|]. split; [rewrite Hsp0'; exact Hsp0|].
           split; [rewrite Esp; unfold RT_STACK; lia|]. split; [rewrite Esp; lia| exact Esp16].
        -- rewrite Esp, (rt_ceil_vsh RT Σ Σ1 Hvs'). lia.
        -- rewrite Hfr'. lia.
        -- lia.
        -- lia.
        -- intros r s'' cf'' (Σ2 & HA5 & Hfr'' & Hcr'' & Hsp0'' & Hvs'' & Hlv'' & Hlk'').
           apply implMA_gret. cbv beta zeta iota.
           apply implMA_gret. cbv beta.
           apply implMA_gret. cbv beta.
           apply implMA_gret. cbv beta iota.
           change (set_ain 0 (set_pos 0 (set_err Z_OK (set_msg None (rw_g0 g))))) with (rw_gS g).
           rewrite gret_mret.
           apply (implMA_ret_evt RT AF nstep _ _ _ Σ2 (fun _ => True) (cfg_model cf'') _
                    (rw_post Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                       (Some (rw_gS g), 0) s'') cf'' mat_stable_true (asta_pin RT Σ2 _ _ cf'' HA5)).
           ++ intros ms5 Hms5. exact (rwA_w4 g p bs r Σ2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m3 c s s'
                                        s'' lo junk3 nxt inp outp skip ni no ti to rst ao how eof past pad0 pad1 p1 p2 ms5
                                        Henv0 Htp Hfr3 FR3 Hhead3 Hzs3 Kt3 Hfields Hmem Hz Hdisj Hrng Hapi Hgok Hnz Hhi
                                        Er Em ltac:(lia) Hsp63 ltac:(rewrite Hsp0'', Hsp0'; exact Hsp0) Hec3 Hms5).
           ++ intros c'' H. destruct (asta_unpin RT Σ2 (fun _ => True) _ _ c'' H) as [HA' _].
              exists Σ2. split; [exact HA'| split; [rewrite Hfr''; exact Hfr'| split; [lia| split; [rewrite Hsp0''; exact Hsp0'|
                split; [rewrite Hvs''; exact Hvs'| split; [lia|]]]]]].
              cbv beta in Hlk''. rewrite <- EOg, <- EO3 in Hlk''. exact (live_keep_trans _ _ _ _ _ _ _ Hlk' Hlk'').
      * (* no message *)
        cbv beta iota.
        apply implMA_gbind. apply implMA_gret. cbv beta zeta iota.
        apply implMA_gret. cbv beta.
        apply implMA_gret. cbv beta.
        apply implMA_gret. cbv beta iota.
        change (set_ain 0 (set_pos 0 (set_err Z_OK (rw_g0 g)))) with (rw_res (rw_g0 g)).
        rewrite (rw_gS_none g Em).
        rewrite gret_mret.
        apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf') _
                 (rw_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                    (Some (rw_gS g), 0) s') c3 mat_stable_true HA3).
        -- intros ms <-. exact (rwA_wnomsg g Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s s' lo
                                  nxt inp outp skip ni no ti to rst ao how eof past pad0 pad1 p1 p2 ms3 Htp Hfields Hmem
                                  Hz Hdisj Hrng Hapi Hgok Hnz Hhi Er Em Herr2 ltac:(lia) Hsp63
                                  ltac:(rewrite Hsp0'; exact Hsp0) H3c).
        -- intros c'' H. destruct (asta_unpin RT Σ1 (fun _ => True) _ _ c'' H) as [HA' _].
           exists Σ1. split; [exact HA'| split; [exact Hfr'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia|]]]]]].
           cbn [fst]. rewrite (rw_owned_none g Em). exact Hlk'.
    + (* lseek failed: -1 *)
      apply implMA_gret. cbv beta iota.
      rewrite gret_mret.
      apply (implMA_ret_evt RT AF nstep _ _ _ Σ1 (fun _ => True) (cfg_model cf') _
               (rw_post Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) (addr (g_self g))
                  (Some g, -1) s') cf' mat_stable_true HA2').
      * intros ms Hms'. exact (rwA_w2f g e Σ1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m m1 c s s' lo junk ms
                                 Henv0 Htp Hfr1 Kt1 FR1 Hf Hapi ltac:(lia) Hsp63 Hseg Hms').
      * intros c'' H. destruct (asta_unpin RT Σ1 (fun _ => True) _ _ c'' H) as [HA' _].
        exists Σ1. split; [exact HA'| split; [exact Hfr'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia| exact Hlk']]]]]].
Qed.

Lemma gz_post_monoA : forall {A : Type} (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (c : Cl) (s : St) (m : mem) (lo : Z) (X K : list (Z * Z)) (O' : A -> list (ptr * Z))
    (R R' : A -> St -> mem -> word -> Prop) (r : A) (s' : St) (ms' : machine_state),
  (forall r s' m' a0', R r s' m' a0' -> R' r s' m' a0') ->
  gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m
    lo X K O' R r s' ms' ->
  gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m
    lo X K O' R' r s' ms'.
Proof.
  intros A Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R R' r s' ms' HR Hp.
  destruct Hp as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 &
                  E & H1 & H2 & H3 & H4 & H5).
  exists x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  apply HR. exact H5.
Qed.

Theorem gzrewind_okA : gzrewind_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                         env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Proof.
  intros f file Hroom Hapi. pose proof (gzrewind_x_okA f file Hroom Hapi) as H.
  unfold gz_contract_A, call_contract_A in *. intros.
  eapply implMA_mono; [eapply H; eassumption|].
  intros r s' cf' (Σ' & HA' & Hq1 & Hq2 & Hq3 & Hq4). exists Σ'. split; [| exact (conj Hq1 (conj Hq2 (conj Hq3 Hq4)))].
  eapply asta_mono; [exact HA'|]. intros ms' [Hp Ha]. split; [| exact Ha].
  eapply gz_post_monoA; [| exact Hp]. intros r' s'' m' a0' [Hq [_ [He Hk]]]. exact (conj Hq (conj He Hk)).
Qed.

End Gzrewind.
