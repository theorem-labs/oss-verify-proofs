(* mmap-port (          ,                    ): ZI_COPY_P closed, for the top's swap of `Hypothesis ZI_COPY_P` into a
   Definition. G1 in its ruled (B) form: pc-inflate's carrier batch makes ZiRepP.isk_ranges' code pointers `0 <= ofs <
   1444` (cut on envz23's ZiRepP         , pc-inflate       ), so ZiCopyL2P's RANGES_LT is one destruct + lia
   ([ranges_lt_ok]); malloc's and free's contracts are the laid DP/RF_malloc_spec / RF_free_spec proofs the top already
   uses. NEW. *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiCopyP ZiCopyL2P. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmt2DP.                              
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

(** G1's (B): isk_ranges keeps both code pointers inside codes[0 .. ENOUGH-1] *)
Lemma ranges_lt_ok : forall s, ZiRepP.isk_ranges s -> ZiCopyP.cp_ok (is_lencode s) /\ ZiCopyP.cp_ok (is_distcode s).
Proof.
  intros s RG.
  destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLC & RDC & _).
  unfold ZiCopyP.cp_ok, ZiCopyP.ENOUGH, ENOUGH_LENS, ENOUGH_DISTS.
  split; [destruct (is_lencode s)| destruct (is_distcode s)]; cbn in *; lia || exact I.
Qed.

(** the top's ZI_COPY_P, closed *)
Definition zi_copy_P_closed : forall rc : runConstT, @ZiStmt2DP.inflateCopy_stmtP rc ZiRepP.srep_inf :=
  fun rc => @ZiCopyL2P.zi_copy_P_ok rc RF_malloc_spec.rmalloc_spec RF_free_spec.rfree_spec_proof ranges_lt_ok.
