(* SPDX-License-Identifier: MIT *)
(** * GzU.UPDecomp — gz_decomp's contract on the empty file at the UBSan 1.4 image

    The statement of gz_decomp at the UBSan image (the walk: the segments read off the image, then
    this proof, with plain 1.4 GzR/RDecomp14 + GzR/PDecomp as the guide).  UBSan gz_decomp at 0x19858: frame 96
    (`add sp,sp,-96`), the UBSan alignment trap on the state (`and a0,a0,7; bnez` to `unimp` at 0x19a24), calls
    gz_avail (0x19a28), inflate (0x19f1c) and gz_error (0x17c60); on the empty file only gz_avail and gz_error run.
    The Section is plain 1.4 PDecomp's Section Decomp at usegs / gzio_pc_u (frame 96 as plain's), with U's image floor
    in law_img (as GzU/UPFetch) and Halign for the alignment trap.  gz_decomp_stmt is PDecomp's generic statement. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame PDecomp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzHead14 GzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require GzContractsRs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UPAvailKit URLook.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Definition UGDC_DECOMP : Z := 0x19884.
Definition UPC_GDC_HEAD : Z := 0x198e4.
Definition UPC_GDC_AVAIL_RET : Z := 0x198f4.
Definition UPC_GDC_TAIL : Z := 0x199c4.
Definition UGZ_AVAIL : Z := 0x19a54.
Definition UGZ_ERROR_FN : Z := 0x17c8c.
Definition UGDC_MSG_EOF : Z := 0x102b0.

(* ------------------------------------------------------------------------- *)

(** A NUL-terminated literal in rodata, with the slack musl's strlen reads past it. *)
Lemma ud_lit : forall m M msg sl, mem_inv usegs m -> 0 <= M -> M + zlen msg + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  ro_bytes usegs M (gz_bytes (msg ++ [0])) -> ro_bytes usegs (M + zlen msg + 1) sl ->
  (- (M + zlen msg + 1)) mod 8 <= Z.of_nat (length sl) -> Forall (fun c => 0 < c < 256) msg ->
  cstr usegs m M msg /\ ro_bytes usegs M (gz_bytes (msg ++ [0]))
  /\ exists sl', ro_bytes usegs (M + zlen msg + 1) sl' /\ (- (M + zlen msg + 1)) mod 8 <= Z.of_nat (length sl')
                 /\ M + zlen msg + 1 + Z.of_nat (length sl') <= 2 ^ 64.
Proof.
  intros m M msg sl MI H0 H1 Hro Hsl Hm8 Hc. split; [split; [|exact Hc]|].
  - apply ro_bytes_at; [exact MI| exact H0| |exact Hro].
    unfold gz_bytes, zlen in *. rewrite length_map, length_app. cbn [length]. lia.
  - split; [exact Hro|]. exists sl. split; [exact Hsl| split; assumption].
Qed.

(** "unexpected end of file" at 0x102b0 (1.4's plain image), then "invalid bit length repeat". *)
Lemma ud_lit_eof : forall m, mem_inv usegs m ->
  cstr usegs m UGDC_MSG_EOF msg_unexpected_eof /\ ro_bytes usegs UGDC_MSG_EOF (gz_bytes (msg_unexpected_eof ++ [0]))
  /\ exists sl, ro_bytes usegs (UGDC_MSG_EOF + zlen msg_unexpected_eof + 1) sl
                /\ (- (UGDC_MSG_EOF + zlen msg_unexpected_eof + 1)) mod 8 <= Z.of_nat (length sl)
                /\ UGDC_MSG_EOF + zlen msg_unexpected_eof + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof.
  intros m MI. unfold msg_unexpected_eof.
  apply (ud_lit m _ _ (gz_bytes [105; 110; 118; 97; 108; 105; 100]));
    [exact MI| vm_compute; discriminate| vm_compute; discriminate
    | apply ro_bytes_b_sound; vm_compute; reflexivity
    | apply ro_bytes_b_sound; vm_compute; reflexivity
    | vm_compute; discriminate| repeat (apply Forall_cons; [lia|]); apply Forall_nil].
Qed.

(** Cells side by side. *)
Lemma ud_rw_cells_app : forall m A B cs1 cs2,
  rw_cells usegs m A cs1 -> rw_cells usegs m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells usegs m A (cs1 ++ cs2).
Proof.
  intros m A B cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)] ->.
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

(** The z_stream head with next_out / avail_out as their own cells hold them. *)
Lemma ud_zs_fix : forall m S ni ai ti no ao to p1 p2 no' ao',
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells usegs m (S + 24) [C8 (wz no'); C4 (wz ao')] ->
  rw_cells usegs m S (zs_head ni ai ti no' ao' to p1 p2).
Proof.
  intros m S ni ai ti no ao to p1 p2 no' ao' H Hc. unfold zs_head in *.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply GzContractsRs.rw_cells_app_rs in H. destruct H as [H1 H]. apply GzContractsRs.rw_cells_app_rs in H.
  destruct H as [_ H3].
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no'); C4 (wz ao'); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no'); C4 (wz ao')] ++ [CB 4 p2; C8 (wz to)]).
  apply (ud_rw_cells_app m S (S + 24)); [exact H1| |].
  2: { change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24. reflexivity. }
  apply (ud_rw_cells_app m (S + 24) (S + 36)); [exact Hc| |].
  2: { change (Z.of_nat (cells_size [C8 (wz no'); C4 (wz ao')])) with 12. lia. }
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24 in H3.
  change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in H3.
  replace (S + 36) with (S + 24 + 12) by lia. exact H3.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handles: after gz_error, and at gz_decomp's exit                     *)
(* ------------------------------------------------------------------------- *)

Section RelP.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.

Local Notation own := (owned dblocks iblocks).
Local Notation grel := (gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_error's handle: x.have [h], the error and the message. *)
Definition ud_ge (g : G) (h e : Z) (mg : option (ptr * list Z)) : G := set_msg mg (set_err e (set_have h g)).

(** What gz_error keeps of a live read handle: [in], [out], the path, the stream's blocks. *)
Definition ud_own_err (g : G) : list (ptr * Z) :=
  buf_allocs (g_in g) ++ buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

(** What gz_error's call keeps from its entry: the stream's private half, [in], the path, the stream's blocks. *)
Definition ud_kept (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE)
  :: fp_of addr (buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g).

Lemma ud_own_err_perm : forall g : G, g_size g <> 0 ->
  Permutation (own (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ ud_own_err g).
Proof.
  intros g Hs. cbn [owned]. unfold gz_allocs, gz_owned, ud_own_err, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs). apply perm_skip.
  rewrite <- app_assoc. apply Permutation_sym.
  eapply perm_trans; [apply Permutation_app_comm|].
  rewrite <- !app_assoc. cbn [app].
  apply Permutation_app_head. apply Permutation_app_head. apply perm_skip. apply Permutation_app_comm.
Qed.

Lemma ud_own_err_owned : forall (g : G) pn, g_size g <> 0 -> In pn (ud_own_err g) -> In pn (gz_owned dblocks iblocks g).
Proof.
  intros g pn Hs Hpn. unfold gz_owned. rewrite (proj2 (Z.eqb_neq _ 0) Hs). unfold ud_own_err in Hpn.
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; left; exact Hpn|].
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; right; exact Hpn|].
  apply in_or_app. right. destruct Hpn as [<-|Hpn]; [left; reflexivity|]. right. apply in_or_app. right. exact Hpn.
Qed.

Lemma ud_own_err_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr (ud_own_err g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, fp_of in H. cbn [map ivs_disjoint fst snd] in H. destruct H as [H _].
  rewrite Forall_forall in H |- *. intros iv Hiv. apply H.
  unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
  apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact (ud_own_err_owned g pn Hs Hpn).
Qed.

Lemma ud_gz_fp_rd : forall (g : G) pi po, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  gz_fp addr dblocks iblocks g =
    [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
     (addr po, addr po + zlen (b_data (g_out g)));
     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
    ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g pi po Hs Hpi Hpo. unfold gz_fp, gz_allocs, gz_owned, buf_allocs, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo. unfold fp_of. cbn [app map fst snd].
  rewrite map_app. reflexivity.
Qed.

Lemma ud_ge_perm : forall (g : G) h e mg, g_size g <> 0 ->
  Permutation ((g_self g, GZ_STATE_SIZE) :: msg_allocs (ud_ge g h e mg) ++ ud_own_err g) (own (Some (ud_ge g h e mg))).
Proof.
  intros g h e mg Hs. apply Permutation_sym. exact (ud_own_err_perm (ud_ge g h e mg) Hs).
Qed.

Lemma ud_ge_ok : forall (g : G) h e mg, gz_ok g -> (h = 0 \/ h = x_have (g_x g)) -> in_int e -> gz_ok (ud_ge g h e mg).
Proof.
  intros g h e mg (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26) Hh He.
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj He (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  change (0 <= h < 2 ^ 31). destruct Hh as [-> | ->]; lia.
Qed.

Lemma ud_ge_er : forall (g : G) h e mg, er_api g -> g_mode g = GZ_READ ->
  (e = Z_BUF_ERROR \/ e = Z_MEM_ERROR) -> (e = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP) ->
  (h = 0 \/ h = x_have (g_x g)) -> msg_ok (ud_ge g h e mg) -> er_api (ud_ge g h e mg).
Proof.
  intros g h e mg H Hm He Hb Hh Hmo _.
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _ & H13 & H14 & _ & H16).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj _ (conj H10 (conj H11
         (conj Hmo (conj H13 (conj H14 (conj _ H16))))))))))))))).
  - change (h <> 0 -> x_next (g_x g) + h = 2 * g_size g). intros N.
    destruct Hh as [E|E]; [contradiction| subst h; exact (H5 N)].
  - change (e = Z_OK \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_BUF_ERROR).
    destruct He as [-> | ->]; [right; right; right| right; left]; reflexivity.
  - change (e = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP). exact Hb.
Qed.

(** The handle after gz_error, with [out] as it was: its head and message written, the
    z_stream's public part as given, the rest kept ([ud_kept]) and [out] still in place. *)
Lemma ud_ge_rel : forall (m m' : mem) (g : G) h e mg nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1
                         p1 p2,
  (h = 0 \/ h = x_have (g_x g)) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  g_mode g = GZ_READ -> g_size g <> 0 ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps usegs (ud_kept g) m m' -> u8arr usegs m' outp (gz_bytes (b_data (g_out g))) ->
  rw_cells usegs m' (addr (g_self g)) (head_cells addr (ud_ge g h e mg) nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, mg = Some (p, bs) ->
     u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (ud_own_err g))) ->
  grel m' (addr (g_self g)) (ud_ge g h e mg).
Proof.
  intros m m' g h e mg nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hh Hf Hmem Hz Hdisj Hrng Hzs Hm Hs Hsrc KP U Hhead Hmsg.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hs) as (pi & Epi & Einp).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  subst inp outp.
  set (pre := [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (ud_gz_fp_rd g pi po Hs Epi Epo).
  assert (Efp' : gz_fp addr dblocks iblocks (ud_ge g h e mg)
                 = pre ++ fp_of addr (msg_allocs (ud_ge g h e mg)) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (ud_gz_fp_rd (ud_ge g h e mg) pi po Hs Epi Epo).
  assert (Eoe : fp_of addr (ud_own_err g) = tl pre ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold ud_own_err, buf_allocs, fp_of. rewrite Epi, Epo. cbn [app map fst snd]. reflexivity. }
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply GzComp.ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply GzComp.ivs_disjoint_app in Drest. destruct Drest as (_ & Dz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a)
                                        (fp_of addr (z_allocs dblocks iblocks g))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q)
                   (pre ++ fp_of addr (z_allocs dblocks iblocks g))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. destruct (Hmsg q cs Em) as (_ & Hq1 & Hq2 & Hq3). rewrite Eoe in Hq3.
    split; [| split; assumption]. unfold pre in Hq3 |- *. cbn [tl app] in Hq3 |- *. exact Hq3. }
  assert (KI : In (addr pi, addr pi + zlen (b_data (g_in g))) (ud_kept g)).
  { right. unfold buf_allocs. rewrite Epi. left. reflexivity. }
  assert (KPa : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (ud_kept g)).
  { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|].
  split.
  { exact Hzs. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split.
    { intros Hol' Hhv. destruct Hh as [Eh|Eh]; [exfalso; apply (Hhv Hm); exact Eh|].
      apply Hf3; [exact Hol'|]. intros Hmr. rewrite <- Eh. exact (Hhv Hmr). }
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg0).
    split.
    { intros _. apply (GzCall.u8arr_agree usegs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact KP| exact KI| lia|]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split; [intros _; exact U|].
    split.
    { intros Ha. destruct (Hsrc Ha) as (off & Eoff). specialize (Huser Ha). rewrite Eoff in Huser.
      change (s_src (g_strm (ud_ge g h e mg))) with (s_src (g_strm g)). rewrite Eoff. cbv iota.
      exact Huser. }
    split.
    { apply (GzCall.u8arr_agree usegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact KP| exact KPa| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (ud_ge g h e mg))) with (s_z (g_strm g)).
    change (gz_live (ud_ge g h e mg)) with (gz_live g).
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps usegs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m').
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        right. apply in_fp. apply in_or_app. right. right. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. apply (GzCall.rw_cells_agree usegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact KP| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      apply (zrd_keeps _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (zri_keeps m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp'. unfold msg_allocs. change (g_msg (ud_ge g h e mg)) with mg.
  split.
  - apply GzComp.ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply GzComp.ivs_disjoint_app. split; [destruct mg as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dz|].
      destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
      apply Forall_app in Hs'. destruct Hs' as [_ Hs']. eapply Forall_impl; [| exact Hs'].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
        rewrite Forall_forall in Hs'. specialize (Hs' a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rz].
    destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

(** gz_decomp's exit handle when nothing was produced: x.have 0, x.next [xn]. *)
Definition ud_h (xn : Z) (g : G) : G := set_xnext xn (set_have 0 g).

(** [gz_fields] for it, with any x.next / next_out / avail_out words (a read handle pins x.next only while x.have is
    not 0, and next_out / avail_out only when compressing). *)
Lemma ud_fields_h : forall (g : G) xn inp outp nxt start skip ni no how eof past rst ao nxt' no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (ud_h xn g) inp outp nxt' start skip ni no' how eof past rst ao'.
Proof.
  intros g xn inp outp nxt start skip ni no how eof past rst ao nxt' no' ao' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _) Hm.
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj H7 _))))))).
  - intros _ Hh. exfalso. apply (Hh Hm). reflexivity.
  - try (apply conj); intros Hc; exfalso; try unfold comp_live in Hc;
      lazymatch type of Hc with _ /\ _ => destruct Hc as (_ & Hc & _) | _ => idtac end;
      change (g_mode g = GZ_WRITE) in Hc; rewrite Hm in Hc; unfold GZ_READ, GZ_WRITE in Hc; lia.
Qed.

Lemma ud_ok_h : forall (g : G) xn, gz_ok g -> 0 <= xn <= 2 * g_size g -> gz_ok (ud_h xn g).
Proof.
  intros g xn (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
               H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26) Hx.
  refine (conj _ (conj Hx (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20
         (conj H21 (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  change (0 <= 0 < 2 ^ 31). lia.
Qed.

Lemma ud_er_h : forall (g : G) xn, er_api g -> er_api (ud_h xn g).
Proof.
  intros g xn H Hm. destruct (H Hm) as (H1 & H2 & H3 & H4 & _ & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 H15)))))))))))))).
  intros N. exfalso. apply N. reflexivity.
Qed.

End RelP.

(** The handle gz_decomp returns from the handle [g1] its loop ends with ([gz_decomp]'s tail, not at Z_STREAM_END). *)
Definition ud_fin {ptr DS IS : Type} (g1 : gzst ptr DS IS) (user : bool) (had : Z) : gzst ptr DS IS :=
  let have := had - s_aout (g_strm g1) in
  let g2 := set_have have g1 in
  if user then g2 else set_xnext (s_nout (g_strm g2) - have) g2.

Lemma ud_fin_h : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (user : bool) (had : Z),
  s_aout (g_strm g) = had ->
  ud_fin g user had = ud_h (if user then x_next (g_x g) else s_nout (g_strm g)) g.
Proof.
  intros ptr DS IS g user had E. unfold ud_fin, ud_h. rewrite E. replace (had - had) with 0 by lia.
  destruct user.
  - destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                   reset skip seek err msg strm]. reflexivity.
  - cbv beta zeta iota. f_equal. cbn. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_decomp                                                                 *)
(* ------------------------------------------------------------------------- *)


(* ------------------------------------------------------------------------- *)
(* The UBSan 1.4 gz_decomp's segments (empty-file paths), from RDecomp14     *)
(* ------------------------------------------------------------------------- *)

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Local Ltac utrap_cmp K :=
  exfalso; revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  simpl; intros K; first [discriminate K | lia].
Lemma land_ones64_d : forall v, Z.land v 18446744073709551615 = v mod 18446744073709551616.
Proof. intros v. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land_ones32_d : forall v, Z.land v 4294967295 = v mod 4294967296.
Proof. intros v. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Ltac upre K := rewrite ?land_ones64_d, ?land_ones32_d in K; rewrite ?zb_lxor_ones in K by lia.
Local Ltac utrap_slt K := exfalso; upre K; slt_norm K; lia.
Local Ltac utrap_lin K := exfalso; upre K; lia.
Local Ltac ubrx := let K := fresh "K" in brf K; try first [utrap_close K | utrap_cmp K | utrap_slt K | utrap_lin K]; try clear K.

Lemma gdc_res : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
  wz (Z.b2z (r mod 18446744073709551616 <? 1) + -1) = wz (if r =? 0 then 0 else -1).
Proof.
  intros r H. destruct (Z.eq_dec r 0) as [->|N]; [reflexivity|].
  replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact N).
  replace (r mod 18446744073709551616 <? 1) with false by (symmetry; apply Z.ltb_ge; Z.div_mod_to_equations; lia).
  reflexivity.
Qed.

Section Decomp.
Variables (A lo had : Z) (gp tp : word).
Variables (pos mode fd path size want inp outp direct ag start past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte) (ti to : Z) (zp1 zp2 : list byte).

Local Notation head have nxt jk how eof :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).
Local Notation zpub ni ain no ao := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAal : A mod 16 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : 0x3fae0 <= lo.
Hypothesis HA63 : A + GZ_STATE_SIZE < 2 ^ 63.
Hypothesis Hhad : 0 <= had < 2 ^ 31.

Local Notation frm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Local Notation DR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4))
       (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6).

Lemma gdc_entry : forall (have nxt jk how eof ni ain no : Z)
    (ra sp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no had) ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists m' j,
               ms' = MS (DR ra (wz (bv_unsigned sp + -96)) t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz 0) s10 s11
                            t3 t4 t5 t6)
                        F (wz UPC_GDC_HEAD) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -96) (frm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -96)
               /\ rw_cells usegs m' A (head have nxt jk how eof) /\ rw_cells usegs m' (A + 136) (zpub ni ain no had)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UGDC_DECOMP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP STK LO1 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_STATE_SIZE in HAlo, HA63. unfold glk_hd in GH. unfold zs_head in ZP.
  unfold UGDC_DECOMP, UPC_GDC_HEAD. carve_frame 96%nat STK.
  do 14 zs.
  replace (Z.land A 7) with 0 by (rewrite land7_mod; lia).
  do 1 zs.
  match goal with |- context [if negb ?c then _ else _] => replace c with true by (vm_compute; reflexivity) end. cbn [negb]. cbv iota.
  do 9 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gdc_head_avail : forall (ni no ao : Z)
    (ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (A + 136) (zpub ni 0 no ao) -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz UPC_GDC_AVAIL_RET) sp t0 t1 t2 (wz A) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11
                                     t3 t4 t5 t6) F (wz UGZ_AVAIL) fc None m (seg_rom usegs))
    (MS (DR ra' sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F (wz UPC_GDC_HEAD) fc None m
        (seg_rom usegs)).
Proof.
  intros until m. intros ZP MI. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold UPC_GDC_HEAD, UPC_GDC_AVAIL_RET, UGZ_AVAIL.
  do 2 zs. br_false. do 2 zs.
  apply evt_done. reflexivity.
Qed.

Lemma gdc_avail_m1 : forall (have nxt jk how eof : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> - 2 ^ 31 <= err < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (DR (wz UPC_GDC_AVAIL_RET) sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz err)
                                                s10 s11 t3 t4 t5 t6) F (wz UPC_GDC_TAIL) fc None m (seg_rom usegs))
    (MS (DR (wz UPC_GDC_AVAIL_RET) sp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz UPC_GDC_AVAIL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH Herr MI. unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo, HA63.
  unfold UPC_GDC_AVAIL_RET, UPC_GDC_TAIL.
  zs. br_true. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gdc_eoi_again : forall (have nxt jk how eof ni no ao : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni 0 no ao) ->
  ag <> 0 -> - 2 ^ 31 <= ag < 2 ^ 31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists a0, ms' = MS (DR (wz UPC_GDC_AVAIL_RET) sp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v
                                                s10 s11 t3 t4 t5 t6) F (wz UPC_GDC_TAIL) fc None m (seg_rom usegs))
    (MS (DR (wz UPC_GDC_AVAIL_RET) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz UPC_GDC_AVAIL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hag Hagr MI. unfold glk_hd in GH. unfold zs_head in ZP.
  unfold GZ_STATE_SIZE in HAlo, HA63. unfold UPC_GDC_AVAIL_RET, UPC_GDC_TAIL.
  zs. br_false. do 2 zs. br_true. do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

Lemma gdc_eoi_err : forall (have nxt jk how eof ni no ao : Z)
    (sp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni 0 no ao) ->
  ag = 0 -> mem_inv usegs m ->
  evt usegs (fun ms' => ms' = MS (DR (wz UPC_GDC_TAIL) sp t0 t1 t2 (wz A) (wz (-5)) (wz UGDC_MSG_EOF)
                                     a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6)
                                 F (wz UGZ_ERROR_FN) fc None m (seg_rom usegs))
    (MS (DR (wz UPC_GDC_AVAIL_RET) sp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 s1v s10 s11 t3 t4 t5 t6) F
        (wz UPC_GDC_AVAIL_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH ZP Hag MI. subst ag. unfold glk_hd in GH. unfold zs_head in ZP.
  unfold GZ_STATE_SIZE in HAlo, HA63. unfold UPC_GDC_AVAIL_RET, UPC_GDC_TAIL, UGZ_ERROR_FN, UGDC_MSG_EOF.
  zs. br_false. do 2 zs. br_true. do 2 zs. br_false. do 5 zs.
  apply evt_done. reflexivity.
Qed.

Lemma gdc_tail : forall (r have nxt jk how eof ni ain no ao : Z) (j : list byte)
    (ra ra' sp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -96) (frm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  stk usegs m lo (bv_unsigned sp + -96) -> lo <= bv_unsigned sp - 96 -> bv_unsigned sp < 2^63 ->
  rw_cells usegs m A (head have nxt jk how eof) -> rw_cells usegs m (A + 136) (zpub ni ain no ao) ->
  ao = had -> 0 <= no < 2 ^ 63 -> - 2 ^ 31 <= r < 2 ^ 31 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (if r =? 1 then 0 else if r =? 0 then 0 else -1))
                             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (head (had - ao) (no - (had - ao)) (if r =? 1 then 0 else jk)
                                         (if r =? 1 then LOOK else how) eof)
               /\ rw_cells usegs m' (A + 136) (zpub ni ain no ao)
               /\ munch [(A, A + GZ_OFF_STRM)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
               /\ stk usegs m' lo (bv_unsigned sp))
    (MS (DR ra' (wz (bv_unsigned sp + -96)) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) s10 s11 t3 t4 t5 t6) F
        (wz UPC_GDC_TAIL) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP Hao Hno Hr MI.
  pose proof (munch_refl [(A, A + GZ_OFF_STRM)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HA63. unfold GZ_OFF_STRM in MU.
  unfold UPC_GDC_TAIL, LOOK. subst ao.
  do 7 zs. ubrx. do 5 zs. (let K := fresh "K" in brf K; try (exfalso; replace (had - had) with 0 in K by lia; rewrite ?Z.mod_0_l, ?Z.lxor_0_r in K by lia; destruct (Z.ltb_spec 0 no); destruct (Z.ltb_spec no 1); try cbn in K; first [discriminate K | lia]); try clear K). do 4 zs.
  rewrite ?(Z.mod_small (had - had) 4294967296) in GH by lia.
  destruct (Z.eq_dec r 1) as [-> | N1].
  - br_false. do 4 zs. do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
  - br_true. replace (r =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1).
    do 2 zs. rewrite (gdc_res r Hr).
    do 12 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [unfold glk_hd; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

End Decomp.


Section DecompU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hsd : 96 <= stack_of FGz_decomp.
Hypothesis Hsda : 96 + stack_of FGz_avail <= stack_of FGz_decomp.
Hypothesis Hsde : 96 + stack_of FGz_error <= stack_of FGz_decomp.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis AVAIL :
  gz_avail_stmtD usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Hypothesis ERR : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rpos := (rd_pos usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma ud_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma ud_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** The model on the empty file: gz_avail, then -1 (state->err), or the end of the input (gz_error(Z_BUF_ERROR)
    unless again). *)
Lemma ud_model : forall (g : G) user s (Q : G * list Z * Z -> St -> machine_state -> Prop) ms,
  s_ain (g_strm g) = 0 ->
  implM usegs (gz_avail gops gfuel g) s (fun z s1 ms1 =>
    (snd z = -1 -> g_err (fst z) <> 1 /\
                   evt usegs (Q (ud_fin (fst z) user (s_aout (g_strm g)), [], if g_err (fst z) =? 0 then 0 else -1) s1) ms1)
    /\ (snd z <> -1 -> s_ain (g_strm (fst z)) = 0 /\
          implM usegs (if g_again (fst z) =? 0 then gz_error gops (fst z) Z_BUF_ERROR (Some msg_unexpected_eof)
                       else gret gops (fst z)) s1
            (fun g' s2 ms2 => evt usegs (Q (ud_fin g' user (s_aout (g_strm g)), [], 0) s2) ms2) ms1)) ms ->
  implM usegs (gz_decomp gops gfuel g user) s Q ms.
Proof.
  intros g user s Q ms Eain H. unfold gz_decomp. cbv zeta.
  destruct gfuel as [|n].
  { cbn [gz_decomp_loop]. apply ud_implM_gbind'. rewrite gunr_munr. apply implM_unr. }
  cbn [gz_decomp_loop]. rewrite Eain. change (0 =? 0) with true. cbv beta iota.
  apply ud_implM_gbind'. apply ud_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s1 ms1 [Hm1 H0]. cbn [fst snd] in Hm1, H0. cbv beta iota.
  destruct (Z.eq_dec ra (-1)) as [Er|Er].
  - subst ra. destruct (Hm1 eq_refl) as [Hne Hev]. change (-1 =? -1) with true. cbv beta iota.
    apply ud_implM_gret. apply evt_done. cbv beta iota.
    replace (g_err ga =? Z_STREAM_END) with false by (symmetry; apply Z.eqb_neq; unfold Z_STREAM_END; exact Hne).
    cbv beta iota. apply ud_implM_gret. unfold ud_fin in Hev. cbv zeta in Hev. exact Hev.
  - destruct (H0 Er) as [Ea Himp]. replace (ra =? -1) with false by (symmetry; apply Z.eqb_neq; exact Er).
    cbv beta iota. rewrite Ea. change (0 =? 0) with true. cbv beta iota.
    apply ud_implM_gbind'. eapply implM_mono; [exact Himp|]. intros g' s2 ms2 Hev. cbv beta.
    apply ud_implM_gret. apply evt_done. cbv beta iota.
    change (Z_OK =? Z_STREAM_END) with false. cbv beta iota. change (Z_OK =? Z_OK) with true. cbv beta iota.
    apply ud_implM_gret. unfold ud_fin in Hev. cbv zeta in Hev. exact Hev.
Qed.

Section Run.
Variables (g0 : G) (Bo : Z) (user : bool) (c : Cl) (sE : St) (mE : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 : word).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_decomp.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hhv0 : x_have (g_x g0) = 0.
Hypothesis Hhad : 0 <= s_aout (g_strm g0) < 2 ^ 31.
Hypothesis HBo : 0 <= Bo < 2 ^ 63.

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).
Local Notation had := (s_aout (g_strm g0)).
Local Notation DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -96)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 136)) (wz had) (wz (-1))
       (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6).
Local Notation pfrm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** gz_decomp's post. *)
Local Notation Qp :=
  (gz_post usegs env frame ra sp gp tp s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 c sE mE lo [] []
     (fun r : G * list Z * Z => own (Some (fst (fst r))))
     (fun r s' m' a0' => rpos g0 A (fst (fst r), snd r) s' m' a0' /\ (snd r = 0 -> g_eof (fst (fst r)) = 1)
                         /\ snd (fst r) = [])).

(** Inside gz_decomp's frame, with the handle [g] at [A]: next_out / avail_out as the caller set them. *)
Definition ud_finv (g : G) (s : St) (m : mem) : Prop :=
  env c s m (own (Some g)) (wz (usp + -96)) tp lo /\ frame c sE s mE m sp []
  /\ (exists j, rw_cells usegs m (usp + -96) (pfrm j s9r s8r s7r s6r s5r s4r s3r s2r s1r s0r ra))
  /\ stk usegs m lo (usp + -96)
  /\ gzh s m A (Some g) /\ g_mode g = GZ_READ /\ gz_er (Some g) /\ rd_ok rd_eof (Some g) s
  /\ same_pos g0 g /\ mem_inv usegs m /\ g_how g = GZIP /\ s_aout (g_strm g) = had
  /\ rw_cells usegs m (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)].

Lemma ud_env0 : 0x3fae0 <= lo /\ usp < 2 ^ 63 /\ A + GZ_STATE_SIZE <= lo.
Proof.
  destruct (law_img _ _ _ _ _ _ _ HenvE) as [H1 H2]. split; [exact H1|]. split; [exact H2|].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  rewrite Forall_forall in Hb. exact (Hb _ (in_gzfp_self addr dblocks iblocks g0)).
Qed.

Lemma ud_spi : bv_unsigned (wz (usp + -96)) = usp + -96.
Proof. pose proof ud_env0 as (H1 & H2 & H3). rewrite unsigned_lit; lia. Qed.

Lemma ud_sp96_mod : bv_unsigned (wz (usp + -96)) mod 16 = 0.
Proof. rewrite ud_spi. pose proof HspE. Z.div_mod_to_equations. lia. Qed.

(** The tail from [UPC_GDC_TAIL] with the handle [g] and s1 = [r] (0, or the error gz_avail left): x.have = 0,
    x.next = next_out, and the return with 0 or -1. *)
Lemma ud_tail : forall (g : G) (r : Z) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  ud_finv g s m -> - 2 ^ 31 <= r < 2 ^ 31 -> r <> 1 ->
  (r <> 0 -> g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR) -> (r = 0 -> g_eof g = 1) -> frm0 fc ->
  evt usegs (Qp (ud_fin g user had, [], if r =? 0 then 0 else -1) s)
    (MS (DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) t3 t4 t5 t6) F (wz UPC_GDC_TAIL) fc None m (seg_rom usegs)).
Proof.
  laws. intros g r s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Ehow & Eao & Hc) Hr Hr1 Hrerr Hreof Hfc.
  pose proof ud_env0 as (Hlo0 & Hsp63 & HAlo). pose proof ud_spi as Hspi.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok].
  destruct (Hok g eq_refl) as [Hgok [HA0 HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof Hfields as (_ & _ & _ & Hfrd & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  pose proof (ud_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs Hc) as ZP.
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  eapply evt_mono.
  { eapply gdc_tail with (A := A) (lo := lo) (had := had) (r := r) (j := j);
      first [exact FR | exact STK | exact GH | exact ZP | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & GH' & ZP' & MU & WM & MI'
              & STK').
  replace (r =? 1) with false in GH' |- * by (symmetry; apply Z.eqb_neq; exact Hr1).
  cbv beta iota in GH' |- *.
  replace (had - had) with 0 in GH' by lia.
  rewrite (ud_fin_h g user had Eao).
  set (xn := if user then x_next (g_x g) else s_nout (g_strm g)).
  assert (Hxn : 0 <= xn <= 2 * g_size g).
  { pose proof Hgok as (_ & Hnx & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hno & _).
    unfold xn. destruct user; lia. }
  (* env: the head writes are the handle's own, then the frame pops *)
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- Hfile in Hn.
    unfold GZ_STATE_SIZE in Hn. unfold GZ_OFF_STRM. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv MUo WM MI') as [Henv' Hfr'].
  assert (STKt : stk usegs m' (bv_unsigned (wz (usp + -96))) usp).
  { rewrite Hspi. eapply pa_stk_sub; [exact STK'| lia]. }
  pose proof (Lpop c s m' _ sp (wz (usp + -96)) tp lo sE mE _ Henv' HenvE ltac:(rewrite Hspi; lia) STKt) as Henv4.
  pose proof (Lmono c s s m m' sp (wz (usp + -96)) [] [] Hfr' ltac:(rewrite Hspi; lia) (fun x H => H)) as Fr2.
  (* the handle at the exit *)
  assert (GH2 := glk_hd_to (ud_h xn g) m' A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g_seek g) _ _ pad0 pad1 Hm L16 GH').
  assert (ZP2 : rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM)
                  (zs_head ni (s_ain (g_strm (ud_h xn g))) ti Bo had to p1 p2)).
  { rewrite <- Hfile. change (s_ain (g_strm (ud_h xn g))) with (s_ain (g_strm g)). rewrite Eain. exact ZP'. }
  rewrite Hfile in GH2, Hz.
  assert (Hrel2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) (ud_h xn g)).
  { refine (gz_rel_hz usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
              m m' g (ud_h xn g) (Bo - 0) inp outp (g_start g) skip ni ni Bo ti to (g_how g) (g_eof g) (g_past g) rst had
              pad0 pad1 p1 p2 nxt (g_start g) skip no (g_how g) (g_eof g) (g_past g) rst ao Hfields Hmem Hz Hdisj Hrng
              _ WM GH2 ZP2 _ Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
    - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB in Hx.
      cbn [outside] in Hx |- *. destruct Hx as [Hx _]. rewrite <- Hfile in Hx. unfold GZ_OFF_STRM.
      split; [lia| exact I].
    - eapply ud_fields_h; [exact Hfields| exact Hm]. }
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbv beta; cbn [fst]; exact Henv4|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)|].
  split; [apply keeps_nil|].
  cbv beta. cbn [fst snd].
  split; [|split; [|reflexivity]].
  2: { intros E. apply Hreof. destruct (Z.eq_dec r 0) as [E0|N]; [exact E0|].
       exfalso. replace (r =? 0) with false in E by (symmetry; apply Z.eqb_neq; exact N). discriminate E. }
  unfold rd_pos. split; [|split].
  - unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
    split; [destruct (r =? 0); [left| right]; reflexivity|]. split; [exact Hm|].
    split; [|split].
    + split; [split; [exact Hfile| rewrite Hfile; exact Hrel2]|].
      intros g1 E. injection E as <-. split; [exact (ud_ok_h g xn Hgok Hxn)| split; assumption].
    + intros g1 E Hm1. injection E as <-. exact (ud_er_h g xn (Her g eq_refl) Hm1).
    + intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm).
  - destruct Hpos as (P1 & P2 & P3 & P4 & P5). refine (conj P1 (conj P2 (conj P3 (conj _ P5)))).
    change (0 = x_have (g_x g0)). rewrite Hhv0. reflexivity.
  - unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz|].
    intros E. destruct (Z.eq_dec r 0) as [E0|N]; [subst r; discriminate E| exact (Hrerr N)].
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input, returning to the tail with
    s1 = 0. *)
Lemma ud_err : forall (g : G) s m (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  ud_finv g s m -> g_eof g = 1 -> frm0 fc ->
  implM usegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) s
    (fun g' s2 ms2 => evt usegs (Qp (ud_fin g' user had, [], 0) s2) ms2)
    (MS (DR (wz UPC_GDC_TAIL) t0 t1 t2 (wz A) (wz (-5)) (wz UGDC_MSG_EOF) a3 a4 a5 a6 a7 (wz 0) t3 t4 t5 t6) F
        (wz UGZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof.
  laws. intros g s m t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Heof1 Hfc.
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Ehow & Eao & Hc).
  pose proof ud_env0 as (Hlo0 & Hsp63 & HAlo). pose proof ud_spi as Hspi. pose proof ud_sp96_mod as Hsp96.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA0 HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) by (intros N; contradiction).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (ud_own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (ud_own_err dblocks iblocks g)).
  { unfold ud_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (ud_own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr usegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  pose proof (ERR g Z_BUF_ERROR (Some msg_unexpected_eof) UGDC_MSG_EOF (ud_own_err dblocks iblocks g) nxt inp outp start
                skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA0) ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz UGZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
  assert (Henv' : env c s m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ ud_own_err dblocks iblocks g)
                    (wz (usp + -96)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (ud_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp96 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite ret_pc_even by (unfold UPC_GDC_TAIL; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (ud_ge g h e' mg) in *.
  (* what gz_error kept *)
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (ud_own_err dblocks iblocks g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps usegs (ud_kept addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold ud_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (ud_own_err dblocks iblocks g)).
  { unfold ud_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr usegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree usegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells usegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  assert (T2 : ud_finv (ud_ge g h e' mg) s' m').
  { split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
    - eapply Lperm; [exact (ud_ge_perm dblocks iblocks g h e' mg Hsz)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]].
    - exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
    - split.
      + split; [exact Hfile|]. rewrite Hfile.
        refine (ud_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg nxt
                  inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm
                  Hsz Hsrc KPe U2 Hhead2 _).
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply ud_ge_ok; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia.
    - exact Hm.
    - intros g1 E Hm1. injection E as <-.
      exact (ud_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1).
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    - destruct Hpos as (P1 & P2 & P3 & P4 & P5). refine (conj P1 (conj P2 (conj P3 (conj _ P5)))).
      change (h = x_have (g_x g0)). rewrite Hhv0. destruct Hh' as [E|E]; [exact E| rewrite E, P4; exact Hhv0].
    - exact MI2.
    - exact Ehow.
    - exact Eao.
    - eapply pa_keeps_cells; [exact Hc| exact Hk2| exact KA| unfold GZ_OFF_STRM; lia|].
      unfold GZ_OFF_STRM, GZ_STATE_SIZE. cbn [cells_size csize Nat.add]. lia. }
  apply (ud_tail (ud_ge g h e' mg) 0 s' m'); [exact T2| lia| lia| intros N; exfalso; apply N; reflexivity
                                            | intros _; exact Heof1| exact Hfc'].
Qed.

Hypothesis HgfE : gzh sE mE A (Some g0).
Hypothesis Hmode : g_mode g0 = GZ_READ.
Hypothesis Her0 : gz_er (Some g0).
Hypothesis Hrok0 : rd_ok rd_eof (Some g0) sE.
Hypothesis Ehow0 : g_how g0 = GZIP.
Hypothesis HcE : rw_cells usegs mE (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)].

(** gz_decomp from its entry. *)
Lemma ud_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  frm0 fc ->
  implM usegs (gz_decomp gops gfuel g0 user) sE Qp
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz A) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 t3 t4 t5 t6)
        F (wz UGDC_DECOMP) fc None mE (seg_rom usegs)).
Proof.
  laws. intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfc.
  pose proof ud_env0 as (Hlo0 & Hsp63 & HAlo). pose proof ud_spi as Hspi. pose proof ud_sp96_mod as Hsp96.
  pose proof (handle_align addr dblocks iblocks env Halign c sE mE g0 sp tp lo HenvE) as HAal.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI0. pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK0.
  pose proof HgfE as Hgz0. destruct Hgz0 as [[Hfile0 Hrel0] Hok0]. destruct (Hok0 g0 eq_refl) as [Hgok0 [HA0 HA63]].
  destruct (Her0 g0 eq_refl Hmode) as (EL & Edir & Eain & _).
  assert (Hsz : g_size g0 <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow0 in E. unfold GZIP, LOOK in E. lia. }
  pose proof Hrel0 as Hrel0'.
  destruct Hrel0' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & _).
  rewrite Eain in Hzs.
  pose proof (ud_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs HcE) as ZP.
  pose proof (glk_hd_of g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hhead) as GH.
  apply ud_model; [exact Eain|].
  eapply implM_evt.
  { eapply gdc_entry with (A := A) (lo := lo) (had := had);
      first [exact GH | exact ZP | exact STK0 | exact MI0 | lia]. }
  intros ms (m1 & j & -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1).
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  assert (T0 : ud_finv g0 sE m1).
  { split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
    - apply (Lpush c sE mE m1 _ sp _ tp lo HenvE); [rewrite Hspi; lia| exact MU1'| exact WM1| exact MI1].
    - apply (Lloc c sE mE m1 sp [] lo MU1 WM1). exists (own (Some g0)), tp, lo. split; [exact HenvE| lia].
    - exists j. exact FR1.
    - exact STK1.
    - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact HgfE| exact Eain| exact MU1| exact WM1|].
      eapply Forall_impl; [| exact Hb]. intros [x y] Hxy. cbn [fst snd disjoint_from] in *. split; [lia| exact I].
    - exact Hmode.
    - exact Her0.
    - exact Hrok0.
    - exact (same_pos_refl g0).
    - exact MI1.
    - exact Ehow0.
    - reflexivity.
    - eapply (GzCall.rw_cells_agree usegs mE m1 _ _ HcE). intros x Hx. apply MU1. cbn [outside]. split; [|exact I].
      change (Z.of_nat (cells_size [C8 (wz Bo); C4 (wz had)])) with 12 in Hx. unfold GZ_OFF_STRM in Hx.
      unfold GZ_STATE_SIZE in HAlo. lia. }
  eapply implM_evt.
  { eapply gdc_head_avail with (A := A) (had := had); first [exact ZP1 | exact MI1 | lia]. }
  intros ms ->.
  pose proof (AVAIL g0 A Bo had Hsz) as AC. unfold gz_contract, call_contract in AC.
  change (wz UGZ_AVAIL) with (wz (gzio_pc_u FGz_avail)).
  pose proof T0 as (Henv1 & Hfr1 & [j0 FR0] & _ & Hgz1 & _ & _ & _ & _ & _ & _ & _ & Hc1).
  eapply implM_mono.
  { eapply AC; [exact Henv1| | rewrite Hspi; lia| exact Hsp96| exact Hfc].
    cbv beta. split; [| exact Hc1]. split; [split; [exact Hgz1| reflexivity]|].
    split; [exact Hmode|]. split; [exact Her0| exact Hrok0]. }
  intros [g1 rr] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & ((Hres & Hpos1 & Hlr1) & Hkp & Hc2)).
  destruct Hres as (Ea0 & Hrr & Hm1 & Hgz2 & Her1 & Hrok1).
  cbn [fst snd] in Ea0, Hrr, Hm1, Hgz2, Her1, Hrok1, Hpos1, Hlr1, Hkp, Henv2.
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold UPC_GDC_AVAIL_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Hkp as (Eout1 & Enout1 & Eaout1 & Ehow1 & Heof1).
  assert (T1 : ud_finv g1 s' m').
  { split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
    - exact Henv2.
    - eapply Ltrans; [exact Hfr1| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]].
    - exists j0. apply (pa_rw_cells_eq usegs m1 m' _ _ FR0). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
    - exact Hgz2.
    - exact Hm1.
    - exact Her1.
    - exact Hrok1.
    - exact Hpos1.
    - exact MI2.
    - exact (eq_trans Ehow1 Ehow0).
    - exact Eaout1.
    - exact Hc2. }
  pose proof Hgz2 as Hgz3. destruct Hgz3 as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g1 eq_refl) as [Hgok2 _].
  destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                     pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & _).
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead2) as GH2.
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _ & _ & _ & _ & _ & Herr1 & _).
  pose proof Hgok2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hie1 & _ & _ & _ & _ & _ & _ &
                       _ & Hag1).
  unfold in_int in Hie1, Hag1.
  cbn [fst snd].
  split.
  - (* gz_avail's -1: s1 = state->err, the tail *)
    intros Erm. subst rr. destruct Hlr1 as [_ Hlr]. specialize (Hlr eq_refl).
    assert (Herr1' : g_err g1 = Z_MEM_ERROR \/ g_err g1 = Z_DATA_ERROR).
    { destruct Herr1 as [E|[E|[E|E]]]; [exfalso; exact (proj1 Hlr E)| left; exact E| right; exact E|].
      exfalso. exact (proj2 Hlr E). }
    split; [destruct Herr1' as [E|E]; rewrite E; unfold Z_MEM_ERROR, Z_DATA_ERROR; lia|].
    eapply evt_cut.
    { eapply gdc_avail_m1 with (A := A) (had := had); first [exact GH2 | exact MI2 | lia]. }
    intros ms (a0' & ->).
    apply (ud_tail g1 (g_err g1) s' m'); [exact T1| lia| | intros _; exact Hlr| | exact Hfc'].
    + destruct Herr1' as [E|E]; rewrite E; unfold Z_MEM_ERROR, Z_DATA_ERROR; lia.
    + intros E. exfalso. destruct Herr1' as [E'|E']; rewrite E' in E; unfold Z_MEM_ERROR, Z_DATA_ERROR in E; lia.
  - (* 0: avail_in is still 0 *)
    intros Nrm. destruct Hrr as [Er0|Er1]; [subst rr| exfalso; exact (Nrm Er1)].
    specialize (Heof1 eq_refl).
    split; [exact Eain1|].
    rewrite Eain1 in Hzs2.
    pose proof (ud_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs2 Hc2) as ZP2.
    destruct (Z.eq_dec (g_again g1) 0) as [Ag|Ag].
    + (* no again: "unexpected end of file" *)
      replace (g_again g1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Ag). cbv beta iota.
      eapply implM_evt.
      { eapply gdc_eoi_err with (A := A) (had := had); first [exact GH2 | exact ZP2 | exact MI2 | exact Ag | lia]. }
      intros ms ->.
      apply (ud_err g1 s' m'); [exact T1| exact Heof1| exact Hfc'].
    + (* again: no error *)
      replace (g_again g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ag). cbv beta iota.
      apply ud_implM_gret. apply evt_done. cbv beta.
      eapply evt_cut.
      { eapply gdc_eoi_again with (A := A) (had := had);
          first [exact GH2 | exact ZP2 | exact MI2 | exact Ag | lia]. }
      intros ms (a0' & ->).
      apply (ud_tail g1 0 s' m'); [exact T1| lia| lia| intros N; exfalso; apply N; reflexivity| intros _; exact Heof1
                                  | exact Hfc'].
Qed.

End Run.

Theorem gz_decomp_ok_u :
  gz_decomp_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Proof using gret_mret gbind_mbind gunr_munr Hsd Hsda Hsde Halign LAWS law_img law_below zrd_frame zri_frame zrd_keeps
  zri_keeps rd_frame AVAIL ERR client.
  unfold gz_decomp_stmt, gz_contract, call_contract. intros g file Bo user Ehow Hhv Hhad HBo.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & Hc).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] Hok]. subst file. subst a0.
  destruct (Hok g eq_refl) as [Hgok _].
  assert (Hhad' : 0 <= s_aout (g_strm g) < 2 ^ 31).
  { pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Ha _] & _).
    lia. }
  change (wz (gzio_pc_u FGz_decomp)) with (wz UGDC_DECOMP).
  eapply ud_main; eassumption.
Qed.


End DecompU.
