(*                                                (         /            ): the old-image import and the declarations stated over the old image removed (carried only: no cone text uses them); every surviving declaration unchanged *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Segs6 DS6 Callee6 CalleeKits6_free DeflBlkApi6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_6_free Defl6_1_free. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import TreesRod.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(*         efl cut: a copy of the image-free definitions of               that the dsl side uses, so it can import them without the efl image. *)

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Variable SSAFE : deflate_state -> Z -> Prop.
Definition bc64_cond (X : deflate_state) : bool :=
  negb (ds_lookahead X =? 0) || (negb (flush =? 0) && negb (ds_status X =? 666)).
Lemma blocks_cond_eq : forall X, blocks_cond X flush = negb (cs_avail_in (ds_strm X) =? 0) || bc64_cond X.
Proof. intros X. unfold blocks_cond, bc64_cond, Z_NO_FLUSH, FINISH_STATE. destruct (_ =? _), (_ =? _), (_ =? _), (_ =? _); reflexivity. Qed.
Lemma apart_from_shrink : forall a n a' n' l,
  apart_from (a, n) l -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_from (a', n') l.
Proof.
  intros a n a' n' l. induction l as [|[b k] l IH]; intros H H1 H2 H3; [exact I|].
  destruct H as [A B]. split; [| exact (IH B H1 H2 H3)]. unfold apart in *. cbn [fst snd] in *. lia.
Qed.
Lemma apart_all_shrink0 : forall a n a' n' l,
  apart_all ((a, n) :: l) -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_all ((a', n') :: l).
Proof. intros a n a' n' l [A B] H1 H2 H3. split; [exact (apart_from_shrink a n a' n' l A H1 H2 H3) | exact B]. Qed.
Definition bst_st (X : deflate_state) (bs : block_state) : deflate_state :=
  match bs with finish_started | finish_done => set_status X 666 | _ => X end.
End Walk.
End FXG.
