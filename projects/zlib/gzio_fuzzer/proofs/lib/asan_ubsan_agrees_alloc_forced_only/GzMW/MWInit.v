(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWInit — gz_init on the instance (gzio model side, D's write half)

    [GzWrite.gz_init g] allocates [in] (double size), and unless direct [out] and the deflate state
    (deflateInit2); each failure frees what it took and ends in gz_error(Z_MEM_ERROR, "out of memory").
    [mw_gz_init]: over [GzM.MOwn.own_g] of the handle's blocks ([GzM.MHandle.hblk]; with [size] = 0 the handle owns
    neither buffer, so the new blocks join its list only when [size] is set), nothing reaches [unr], and the result
    is one of [init_fail] (size still 0, the error set), [init_comp] (both buffers and the stream, the stream's
    deflateInit2 facts [Pinit]) or [init_dir] (direct: [in] only).  deflateInit2 is taken by [DINIT], MHandle's
    [d_init2_ok] with the init facts [Pinit] of its state. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame MWError.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Init.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.

Local Notation gops :=
  (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).
Local Notation dblk := (dblk dblocks).

(** What deflateInit2's state satisfies (on the instance: the deflate invariant, live, its budget). *)
Variable Pinit : DS -> Prop.
Hypothesis DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (d_init2 lv st)
  (fun r s mo => (match r with inl d => own_g (dblk d ++ X) s mo /\ Pinit d | inr _ => own_g X s mo end) /\ R s).

(** The bytes of a fresh block. *)
Definition fresh_bytes (bs : list Z) (n : Z) : Prop := Forall (fun c => 0 <= c < 256) bs /\ length bs = Z.to_nat n.

(** gz_init's failure: [size] still 0, gz_error(Z_MEM_ERROR) on the handle with whichever buffers it had set. *)
Definition init_fail (g g' : G) : Prop :=
  exists (g0 : G) (q : option gptr),
    (g0 = g
     \/ (exists pi inb, g0 = set_in (mkBuf (Some pi) inb) g)
     \/ (exists pi inb po outb, g_direct g = 0 /\ g0 = set_out (mkBuf (Some po) outb) (set_in (mkBuf (Some pi) inb) g)))
    /\ g' = gz_error_res g0 Z_MEM_ERROR (Some msg_out_of_memory) q.

(** Success, compressing: both buffers and the stream; next_out / x.next at out's start, avail_out = size. *)
Definition init_comp (g g' : G) : Prop :=
  exists pi inb po outb d,
    fresh_bytes inb (g_want g * 2) /\ fresh_bytes outb (g_want g) /\ Pinit d
    /\ g' = set_xnext 0 (set_nout 0 (set_aout (g_want g) (set_size (g_want g)
              (set_z (ZDef d) (set_out (mkBuf (Some po) outb) (set_in (mkBuf (Some pi) inb) g)))))).

(** Success, direct: [in] only. *)
Definition init_dir (g g' : G) : Prop :=
  exists pi inb, fresh_bytes inb (g_want g * 2) /\ g' = set_size (g_want g) (set_in (mkBuf (Some pi) inb) g).

(** With [size] = 0 the handle's blocks ignore the buffers. *)
Lemma hblk_size0_in : forall (g : G) b, g_size g = 0 -> hblk (Some (set_in b g)) = hblk (Some g).
Proof. intros g b E. rewrite !hblk_eq. cbn [set_in g_self g_size g_in g_out g_path g_msg g_strm]. rewrite E. reflexivity. Qed.

Lemma hblk_size0_out : forall (g : G) b, g_size g = 0 -> hblk (Some (set_out b g)) = hblk (Some g).
Proof. intros g b E. rewrite !hblk_eq. cbn [set_out g_self g_size g_in g_out g_path g_msg g_strm]. rewrite E. reflexivity. Qed.

Lemma mw_gz_init : forall (Y : list bptr) (g : G) (R : GSt -> Prop), ghost_only R ->
  g_size g = 0 -> s_z (g_strm g) = ZNone -> (g_direct g <> 0 -> b_ptr (g_out g) = None) -> msg_ok g ->
  8 <= g_want g ->
  mspec (fun s mo => own_g (hblk (Some g) ++ Y) s mo /\ R s) (gz_init gops g)
        (fun r s mo => (own_g (hblk (Some (fst r)) ++ Y) s mo
                        /\ ((snd r = -1 /\ init_fail g (fst r))
                            \/ (snd r = 0 /\ g_direct g = 0 /\ init_comp g (fst r))
                            \/ (snd r = 0 /\ g_direct g <> 0 /\ init_dir g (fst r)))) /\ R s).
Proof.
  intros Y g R HR Hs0 Hz0 Hdo Hmsg Hw. unfold gz_init. cbn [gbind gret gzops gmalloc gfresh gfree gd_init2].
  eapply mspec_bind; [apply (g_malloc_spec_R (hblk (Some g) ++ Y) (g_want g * 2) R HR); lia|].
  intros [pi|]; cbv beta iota.
  2:{ (* no [in]: gz_error *)
    eapply mspec_bind; [apply (mw_gz_error dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                 i_init2 i_inflate i_reset i_end Y g Z_MEM_ERROR (Some msg_out_of_memory) R HR Hmsg)|].
    intros g'. apply mspec_ret. intros s mo [[[q Eq] Ho] Hr]. split; [|exact Hr]. split; [exact Ho|].
    left. split; [reflexivity|]. exists g, q. split; [left; reflexivity | exact Eq]. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_fresh_spec (fun s mo => (own_g (fst pi :: hblk (Some g) ++ Y) s mo
                                                         /\ g_want g * 2 < 2 ^ 63) /\ R s) pi (g_want g * 2))|].
    intros s mo H. exact H. }
  intros inb. cbv beta zeta.
  apply mspec_pointwise. intros s0 mo0 (((Ho0 & _) & Hr0) & Hib & Hil).
  set (g1 := set_in (mkBuf (Some pi) inb) g).
  assert (Hb1 : hblk (Some g1) = hblk (Some g)) by (apply hblk_size0_in; exact Hs0).
  destruct (Z.eqb_spec (g_direct g1) 0) as [Hd|Hd].
  2:{ (* direct: done *)
    apply mspec_ret. intros s mo [-> ->]. split; [|exact Hr0]. split.
    - eapply own_g_perm; [| exact Ho0]. unfold g1 in *. cbn [fst snd].
      assert (Eo : b_ptr (g_out g) = None) by (apply Hdo; exact Hd).
      rewrite !hblk_eq. cbn [set_size set_in g_self g_size g_in g_out g_path g_msg g_strm b_ptr g_want].
      rewrite Hs0, Hz0, Eo.
      replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia). change (0 =? 0) with true.
      cbn [oblk app zblk]. solve_Permutation.
    - right. right. split; [reflexivity|]. split; [exact Hd|]. exists pi, inb. split; [split; assumption | reflexivity]. }
  eapply mspec_bind; [eapply mspec_pre; [apply (g_malloc_spec_R (fst pi :: hblk (Some g) ++ Y) (g_want g1) R HR); cbn; lia
                                        | intros s mo [-> ->]; split; [exact Ho0 | exact Hr0]]|].
  intros [po|]; cbv beta iota.
  2:{ (* no [out]: free [in], gz_error *)
    eapply mspec_bind; [apply (g_free_spec_R (hblk (Some g) ++ Y) pi R HR)|].
    intros u.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (mw_gz_error dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                  i_init2 i_inflate i_reset i_end Y g1 Z_MEM_ERROR (Some msg_out_of_memory) R HR Hmsg)|].
      intros s mo Ho. rewrite Hb1. exact Ho. }
    intros g'. apply mspec_ret. intros s mo [[[q Eq] Ho] Hr]. split; [|exact Hr]. split; [exact Ho|].
    left. split; [reflexivity|]. exists g1, q. split; [right; left; exists pi, inb; reflexivity | exact Eq]. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (g_fresh_spec (fun s mo => (own_g (fst po :: fst pi :: hblk (Some g) ++ Y) s mo
                                                         /\ g_want g1 < 2 ^ 63) /\ R s) po (g_want g1))|].
    intros s mo H. exact H. }
  intros outb. cbv beta zeta.
  apply mspec_pointwise. intros s1 mo1 (((Ho1 & _) & Hr1) & Hob & Hol).
  set (g2 := set_out (mkBuf (Some po) outb) g1).
  assert (Hb2 : hblk (Some g2) = hblk (Some g)) by (unfold g2; rewrite hblk_size0_out by exact Hs0; exact Hb1).
  eapply mspec_bind.
  { eapply mspec_pre; [apply (DINIT (fst po :: fst pi :: hblk (Some g) ++ Y) (g_level g2) (g_strategy g2) R HR)|].
    intros s mo [-> ->]. split; [exact Ho1 | exact Hr1]. }
  intros [d|rc]; cbv beta iota.
  - (* the stream: success *)
    apply mspec_ret. intros s mo [[Ho Hp] Hr]. split; [|exact Hr]. split.
    + eapply own_g_perm; [| exact Ho]. unfold g2, g1 in *. cbn [fst snd].
      rewrite !hblk_eq. cbn [set_xnext set_nout set_aout set_size set_z set_strm set_out set_in set_x g_self g_size g_in
                            g_out g_path g_msg g_strm s_z b_ptr g_want].
      rewrite Hs0, Hz0. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      change (0 =? 0) with true. cbn [oblk app zblk]. solve_Permutation.
    + right. left. split; [reflexivity|]. split; [exact Hd|].
      exists pi, inb, po, outb, d. split; [split; assumption|]. split; [split; assumption|]. split; [exact Hp|].
      reflexivity.
  - (* no stream: free both, gz_error *)
    eapply mspec_bind.
    { eapply mspec_pre; [apply (g_free_spec_R (fst pi :: hblk (Some g) ++ Y) po R HR)|]. intros s mo Ho. exact Ho. }
    intros u.
    eapply mspec_bind; [apply (g_free_spec_R (hblk (Some g) ++ Y) pi R HR)|]. intros u'.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (mw_gz_error dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                  i_init2 i_inflate i_reset i_end Y g2 Z_MEM_ERROR (Some msg_out_of_memory) R HR Hmsg)|].
      intros s mo Ho. rewrite Hb2. exact Ho. }
    intros g'. apply mspec_ret. intros s mo [[[q Eq] Ho] Hr]. split; [|exact Hr]. split; [exact Ho|].
    left. split; [reflexivity|].
    exists g2, q. split; [right; right; exists pi, inb, po, outb; split; [exact Hd | reflexivity] | exact Eq].
Qed.

End Init.
