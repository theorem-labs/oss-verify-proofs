(*               (          ): ZL2W/RtM2KitB2J.v from ZL2W/RtM2KitA2J.v, stage md5                                  *)
(** * ZL2W.RtM2KitB2J — RtM2KitB2's model-effect lemmas at JM (g-residue,           ; my walk rename).  NEW.
    implM_bind' / implM_ebind / implM_eret / implM_eabort / implM_mchk, each at       's JM (ImplJAProofs r4's
    JM_bind; JM_evt as the Section hypothesis [JMEVT], since ImplJAProofs proves it under two instance facts).  The
    rest of RtM2KitB2 (cells, keeps, carry, shadow) reads no implM and is used as it is. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2Defs.
(* RT_iface is Required, not Imported: its entry constants (e_malloc : Z, ...) would shadow RtMProg's effects *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Local Open Scope Z_scope.

Local Notation psegs := RtImageB.rtb_psegs.

Section EffJ.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
Context {St ptr : Type}.
Variable e : rt_eff (@M St) ptr.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis JMEVT : JM_evt_stmt step nexit silent MR RT (St := St).

Local Notation JMs := (JM step nexit silent MR RT).

Lemma JM_bind' : forall {A B} (m : @M St A) (f : A -> @M St B) s Q Σ ms,
  JMs m s (fun a s' Σ' ms' => JMs (f a) s' Q Σ' ms') Σ ms -> JMs (mbind m f) s Q Σ ms.
Proof.
  intros A B m f s Q Σ ms H. eapply (JM_bind step nexit silent MR RT); [exact H| intros a s' Σ' ms' H'; exact H'].
Qed.

Lemma JM_ebind : forall {A B} (m : @M St A) (f : A -> @M St B) s Q Σ ms,
  JMs m s (fun a s' Σ' ms' => JMs (f a) s' Q Σ' ms') Σ ms -> JMs (e_bind e m f) s Q Σ ms.
Proof using step nexit silent MR RT St ptr e MON. intros A B m f s Q Σ ms H. destruct MON as (EB & _). rewrite (EB _ _ m f). apply JM_bind'. exact H. Qed.

Lemma JM_eret : forall {A} (a : A) s Q Σ ms, evt psegs (Q a s Σ) ms -> JMs (e_ret e a) s Q Σ ms.
Proof using step nexit silent MR RT St ptr e MON JMEVT.
  intros A a s Q Σ ms H. destruct MON as (_ & ER & _). rewrite ER.
  apply (JMEVT _ _ s Q (Q a s Σ) Σ ms H). intros ms' HQ. apply JM_ret. exact HQ.
Qed.

Lemma JM_eabort : forall {A} s (Q : A -> St -> RT_iface.rts RT -> machine_state -> Prop) Σ ms, JMs (e_abort e) s Q Σ ms.
Proof using step nexit silent MR RT St ptr e MON. intros A s Q Σ ms. destruct MON as (_ & _ & _ & EA). rewrite EA. apply JM_unr. Qed.

Lemma JM_mchk : forall {B} r (k : @M St B) s Q Σ ms,
  (r = 0 -> JMs k s Q Σ ms) -> JMs (e_bind e (mchk e r RZ_OK RZ_OK RZ_OK) (fun _ => k)) s Q Σ ms.
Proof using step nexit silent MR RT St ptr e MON JMEVT.
  intros B r k s Q Σ ms H. apply JM_ebind. unfold mchk, RZ_OK.
  destruct (Z.eqb_spec r 0) as [->|NE]; cbn [orb].
  - apply JM_eret. apply evt_done. apply H. reflexivity.
  - apply JM_eabort.
Qed.

End EffJ.
