(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_adorecE.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                                (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; REVIEW lines 0. The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* mmap-port (W4's free-list piece (e), ADorecS r2 drec_hiframeA): DREC across writes at or above ATOP (DoRecycle's
   frame and the tmp cache). AREP through ARepExt.AREP_frame_ext (its third case, ATOP <= fst iv); ASec over DREC's longer
   chunk list as ASEC_of at qplus st [one batch of the pending chunks], through ASecFrame.asec_hs_frame (every address
   at or above ATOP is aknown). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import ARepExt ASecFrame.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Lemma sec_chunks_of_qplusE : forall st bs,
  sec_chunks_of (qplus st bs) = sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs).
Proof.
  intros st bs. unfold sec_chunks_of, achunks, qplus, set_qglob. cbn [a_live a_qloc a_qglob].
  rewrite !flat_map_app, !List.filter_app, <- !app_assoc. reflexivity.
Qed.

Theorem drec_hiframe : drec_hiframeA.
Proof.
  intros H RNG L st X ex m m' W DR HL MU WM HW.
  destruct DR as (AR & AS & AN & RS & CI).
  pose proof AS as ((ALO & _) & _).
  assert (HL' : ahole_laws (hqs_off H)).
  { destruct HL as [HQ HS HD HF HB]. constructor; [intros; exact I| intros; exact I| exact HD| exact HF| exact HB]. }
  split; [| split; [| exact (conj AN (conj RS CI))]].
  - eapply (AREP_frame_ext (hqs_off H) HL'); [exact ALO| exact AR| exact MU| exact WM|].
    rewrite Forall_forall in HW |- *. intros iv IN _. right. right. left. exact (HW iv IN).
  - pose proof (asec_hs_frame L (qplus st [mkABatch 0 0 ex]) (qplus st [mkABatch 0 0 ex]) X X m m' W) as F.
    unfold ASEC_of in F. rewrite sec_chunks_of_qplusE in F. cbn [flat_map b_chunks] in F. rewrite app_nil_r in F.
    apply F; [exact AS| exact MU| exact WM| | apply sec_same_refl].
    unfold sec_untouched. rewrite Forall_forall in HW |- *. intros iv IN a Ha. unfold aknown.
    right. right. right. right. left. specialize (HW iv IN). lia.
Qed.

End CANSEC1.
