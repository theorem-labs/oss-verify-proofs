(** * MgU.GzI.IInstanceMU — the inflate side of the gz_ops instance (owner pc-inflate)

    What GzRel / GzContracts / GzR take as section variables for the inflate stream, given for the light
    representation of GzI/GiEnd: on the read paths plain halts reaches the temp file is empty, inflate never
    runs, and the stream inflateEnd gets is exactly as inflateInit2(strm, 31) left it.
    - [IS := ptr]: the inflate state block, 7176 bytes at zlib 1.4 (zcalloc's malloc);
    - [iblocks i := [(i, 7176)]]; [i_tin], [i_tout] := 0 (no byte is ever inflated);
    - [zri m S i := gi_rep m S (addr i)]: the z_stream at [S] points to the block, and the block holds what
      inflateReset2 writes at windowBits 31 (GiEndMU.gi_state);
    - [gi_init2_of]: inflateInit2's allocation, [inl p] for the block or [inr Z_MEM_ERROR];
      [gi_end_of]: inflateEnd's free of the block (the window was never allocated), Z_OK.
    [zri_keep] is GzContracts.zri_keep_law for it, [zri_frame] the frame hypothesis GzR and GzP take.
    [zriG segs zc zf] / [zriG_keep] / [zriG_frame] are the same over any segment list and zcalloc / zcfree
    addresses: the ASan tier's relation is [zriG asegs ZA_ZCALLOC ZA_ZCFREE] (zriA), and the plain names above are
    their instances at usegs and [Z_ZCALLOC] / [Z_ZCFREE].

    [MgU/GzI/IInstanceMU:        , H-ubsan U5 (a) (ii), 2026-11-04.  GzI/IInstance ported to minigzip's UBSan image MU
     by                      (psegs -> usegs, MU's pcs and addresses, the image bound 0x42000, pc-inflate's
     MU stream relation GzI/IInstRU / IInstRUi for IInstRS / IInstRSi); hand edits for UBSan's checks are
     marked (* MU: *).  NEW.] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiReset2MU GiEndMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The inflate state's size (sizeof(struct inflate_state) in gzio's 1.4 link: zcalloc(1, 7176)). *)
Definition GI_STATE_SIZE : Z := 7176.

Lemma ii_disj_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' ->
  disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn; intros a n a' n' H H1 H2 H3; [exact I|].
  destruct H as [H4 H5]. split; [lia| eapply IH; eassumption].
Qed.

(** Cells inside an interval a callee keeps. *)
Lemma ii_keeps_cells : forall segs K (m m' : mem) A cs lo hi, rw_cells segs m A cs -> keeps segs K m m' ->
  In (lo, hi) K -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi -> rw_cells segs m' A cs.
Proof.
  intros segs K m m' A cs lo hi Hc Hk Hin H1 H2. eapply GzCall.rw_cells_agree; [exact Hc|].
  eapply GzCall.keeps_agree_iv; [exact Hk| exact Hin| exact H1| exact H2].
Qed.

Lemma ii_post31_size : forall S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140,
  Z.of_nat (cells_size (ireset_post31 S As v32 v92 v96 v100 v120 v124 v128 v132 v136 v140)) = 168.
Proof. intros. reflexivity. Qed.

Lemma ii_tail_size : forall (v w : word) (padT : list byte), Z.of_nat (cells_size [C8 v; C4 w; CB 4 padT]) = 16.
Proof. intros. reflexivity. Qed.

Lemma ii_priv_size : forall As jdt jrs, Z.of_nat (cells_size (gi_priv As jdt jrs)) = 64.
Proof. intros. reflexivity. Qed.

Lemma ii_privG_size : forall zc zf As jdt jrs, Z.of_nat (cells_size (gi_privG zc zf As jdt jrs)) = 64.
Proof. intros. reflexivity. Qed.

(** The relation and its two laws over any segment list and any zcalloc / zcfree addresses (the ASan tier's zriA is
    [zriG asegs ZA_ZCALLOC ZA_ZCFREE]); Section Instance below has the plain ones, at usegs. *)
Section InstanceG.
Variable segs : list Segment.
Variables (zc zf : Z).
Context {ptr : Type}.
Variable addr : ptr -> Z.

Definition zriG (m : mem) (S : Z) (i : ptr) : Prop := gi_repG segs zc zf m S (addr i).

Lemma zriG_keep : forall m m' S i, zriG m S i ->
  keeps segs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr [(i, GI_STATE_SIZE)]) m m' -> zriG m' S i.
Proof.
  intros m m' S i [(v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & C1 & C2)
                   (jdt & jrs & C3)] K.
  unfold fp_of in K. cbn [map fst snd] in K. unfold ZSTREAM_PUB, ZSTREAM_SIZE, GI_STATE_SIZE in K.
  split.
  - exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split.
    + eapply ii_keeps_cells; [exact C1| exact K| right; left; reflexivity| lia|]. rewrite ii_post31_size. lia.
    + eapply ii_keeps_cells; [exact C2| exact K| right; left; reflexivity| lia|]. rewrite ii_tail_size. lia.
  - exists jdt, jrs. eapply ii_keeps_cells; [exact C3| exact K| left; reflexivity| lia|]. rewrite ii_privG_size. lia.
Qed.

Lemma zriG_frame : forall W m m' S i, zriG m S i -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr [(i, GI_STATE_SIZE)]) ->
  zriG m' S i.
Proof.
  intros W m m' S i [(v32 & v92 & v96 & v100 & v120 & v124 & v128 & v132 & v136 & v140 & vwas & padT & C1 & C2)
                     (jdt & jrs & C3)] MU WM D1 D2.
  unfold fp_of in D2. cbn [map fst snd] in D2. inversion D2 as [|? ? D _]; subst. cbn [fst snd] in D.
  unfold ZSTREAM_PUB, ZSTREAM_SIZE in D1. unfold GI_STATE_SIZE in D.
  split.
  - exists v32, v92, v96, v100, v120, v124, v128, v132, v136, v140, vwas, padT. split.
    + eapply rw_cells_transport; [exact C1| exact MU| exact WM|].
      rewrite ii_post31_size. eapply ii_disj_sub; [exact D| lia| lia| lia].
    + eapply rw_cells_transport; [exact C2| exact MU| exact WM|].
      rewrite ii_tail_size. eapply ii_disj_sub; [exact D| lia| lia| lia].
  - exists jdt, jrs. eapply rw_cells_transport; [exact C3| exact MU| exact WM|].
    rewrite ii_privG_size. eapply ii_disj_sub; [exact D1| lia| lia| lia].
Qed.
End InstanceG.

Section Instance.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable mal : Z -> @M St (option ptr).
Variable fre : option ptr -> @M St unit.

Definition iblocks (i : ptr) : list (ptr * Z) := [(i, GI_STATE_SIZE)].
Definition i_tin (i : ptr) : Z := 0.
Definition i_tout (i : ptr) : Z := 0.

Definition zri (m : mem) (S : Z) (i : ptr) : Prop := zriG usegs Z_ZCALLOC Z_ZCFREE addr m S i.

(** inflateInit2(strm, 31): the state block from zcalloc, or Z_MEM_ERROR (nothing allocated). *)
Definition gi_init2_of : @M St (ptr + Z) :=
  mbind (mal GI_STATE_SIZE) (fun r =>
  match r with
  | Some p => mret (inl p)
  | None => mret (inr Z_MEM_ERROR)
  end).

(** inflateEnd: the window was never allocated (inflate never ran), so only the state block is freed. *)
Definition gi_end_of (i : ptr) : @M St Z := mbind (fre (Some i)) (fun _ => mret Z_OK).

(** [zri] reads only the stream's private 64 bytes and the state block ([GzContracts.zri_keep_law]). *)
Lemma zri_keep : forall m m' S i, zri m S i ->
  keeps usegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Proof. exact (zriG_keep usegs Z_ZCALLOC Z_ZCFREE addr). Qed.

(** ... and writes that miss them leave it alone (the frame hypothesis GzR and GzP take). *)
Lemma zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Proof. exact (zriG_frame usegs Z_ZCALLOC Z_ZCFREE addr). Qed.

End Instance.
