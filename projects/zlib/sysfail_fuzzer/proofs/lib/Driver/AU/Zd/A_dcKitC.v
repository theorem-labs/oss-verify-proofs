(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dcKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).
Definition srcC_cl (pv S : Z) (cs : dcs) (z0 z1 : list byte) (ws hs lb : Z) (wsrc psrc hsrc bsrc : list byte)
    : list (Z * list cell) :=
  [(S, dc_cells cs); (pv, zs_cellsA z0 S ZA0 ZF0 0 z1);
   (c_win cs, [CB (Z.to_nat (2 * ws)) wsrc]); (c_prv cs, [CB (Z.to_nat (2 * ws)) psrc]);
   (c_hd cs, [CB (Z.to_nat (2 * hs)) hsrc]); (c_pb cs, [CB (Z.to_nat (4 * lb)) bsrc])].
Definition srcC (m : mem) (pv S : Z) (cs : dcs) (z0 z1 : list byte) (ws hs lb : Z) (wsrc psrc hsrc bsrc : list byte)
    : Prop :=
  Forall (fun c => rw_cells psegsAUS m (fst c) (snd c)) (srcC_cl pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc).
Definition srcC_ivls (pv S : Z) (cs : dcs) (ws hs lb : Z) : list (Z * Z) :=
  [(S, 5968); (pv, 112); (c_win cs, 2 * ws); (c_prv cs, 2 * ws); (c_hd cs, 2 * hs); (c_pb cs, 4 * lb)].
Lemma srcC_intro : forall (m : mem) pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  rw_cells psegsAUS m S (dc_cells cs) -> rw_cells psegsAUS m pv (zs_cellsA z0 S ZA0 ZF0 0 z1) ->
  rw_cells psegsAUS m (c_win cs) [CB (Z.to_nat (2 * ws)) wsrc] -> rw_cells psegsAUS m (c_prv cs) [CB (Z.to_nat (2 * ws)) psrc] ->
  rw_cells psegsAUS m (c_hd cs) [CB (Z.to_nat (2 * hs)) hsrc] -> rw_cells psegsAUS m (c_pb cs) [CB (Z.to_nat (4 * lb)) bsrc] ->
  srcC m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof.
  intros m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc H1 H2 H3 H4 H5 H6. unfold srcC, srcC_cl.
  apply Forall_cons; [exact H1|]. apply Forall_cons; [exact H2|]. apply Forall_cons; [exact H3|].
  apply Forall_cons; [exact H4|]. apply Forall_cons; [exact H5|]. apply Forall_cons; [exact H6|]. apply Forall_nil.
Qed.
Lemma srcC_elim : forall (m : mem) pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcC m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc ->
  rw_cells psegsAUS m S (dc_cells cs) /\ rw_cells psegsAUS m pv (zs_cellsA z0 S ZA0 ZF0 0 z1)
  /\ rw_cells psegsAUS m (c_win cs) [CB (Z.to_nat (2 * ws)) wsrc] /\ rw_cells psegsAUS m (c_prv cs) [CB (Z.to_nat (2 * ws)) psrc]
  /\ rw_cells psegsAUS m (c_hd cs) [CB (Z.to_nat (2 * hs)) hsrc] /\ rw_cells psegsAUS m (c_pb cs) [CB (Z.to_nat (4 * lb)) bsrc].
Proof.
  intros m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc F. unfold srcC, srcC_cl in F.
  repeat match type of F with Forall _ (_ :: _) => let G := fresh "G" in apply Forall_cons_iff in F; destruct F as [G F] end.
  cbv beta in *. cbn [fst snd] in *. split; [exact G|]. split; [exact G0|]. split; [exact G1|].
  split; [exact G2|]. split; [exact G3|]. exact G4.
Qed.
Lemma srcC_sizes : forall pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc, 0 <= ws -> 0 <= hs -> 0 <= lb ->
  map (fun c => (fst c, Z.of_nat (cells_size (snd c)))) (srcC_cl pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc)
  = srcC_ivls pv S cs ws hs lb.
Proof.
  intros pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc W0 H0 L0. unfold srcC_cl, srcC_ivls. cbn [map fst snd].
  rewrite dc_cells_sizeZA, zs_cellsA_size.
  cbn [cells_size csize]. rewrite !Nat.add_0_r, !Z2Nat.id by lia. reflexivity.
Qed.
Lemma srcC_tr : forall (m m' : mem) W pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc,
  srcC m pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc -> munch W m m' -> wmono psegsAUS m m' -> 0 <= ws -> 0 <= hs -> 0 <= lb ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv)) (srcC_ivls pv S cs ws hs lb) ->
  srcC m' pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc.
Proof.
  intros m m' W pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc F MU WM W0 H0 L0 FA.
  rewrite <- (srcC_sizes pv S cs z0 z1 ws hs lb wsrc psrc hsrc bsrc W0 H0 L0) in FA.
  unfold srcC in *. induction F as [|[A cs'] l RW F IH]; [constructor|].
  cbn [map] in FA. apply Forall_cons_iff in FA as [D FA]. cbn [fst snd] in RW, D.
  constructor; [| exact (IH FA)]. cbn [fst snd].
  exact (rw_cells_transport psegsAUS _ m m' _ _ RW MU WM D).
Qed.
