(* SPDX-License-Identifier: MIT *)
(* coturn MAIN TREE COLLECTOR, image B. A computation, not a proof: it proves nothing and no certificate
   depends on its correctness; a collected tree is certified afterwards by one [mtree_ok] reflection per r.

   [tcol rsb esc ch C t] walks a released main tree top-down exactly as [MainGlueB.mtree_ok] does (same classes, same
   start templates: a child starts from its parent's table entry, MCase children from [mcase_lo/hi] on the scrutinee
   shifted by [esc]) and at every node makes one run of [TreeCol1.tc_run], the per-node collector, on the node's plan
   renumbered by [VarShift.pshj]. The output tree carries every node's collected table, its rewritten plan and, for
   each hole with an rtree child, the shape of the child's own run, so tables are per node (the tree checker never
   requires two nodes to share one). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.coturn.FuzzStunClient.lib.Asan Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanMainLib AsanShape MainGlueDefsB MainGlueB ItabBoth.
From OSSVerify.Proofs.coturn.FuzzStunClient.lib.Asan Require Import VarShift MainCol TreeCol1.
From OSSVerify.Proofs.coturn.FuzzStunClient.lib.Asan Require Export TreeColLib.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Section TCol.
  Variable rsb : bool.
  (* The shift applied to an [MCase] scrutinee (see the MCase arm below): every caller passes [VarShift.esh]. *)
  Variable esc : expr -> expr.
  Definition runnode (C : class) (ch : acs) (p : plan) (seed : list (nat * acs)) : plan * list (nat * acs) * option shape * rowN :=
    let '(q, H, s, lg) :=
      tc_run BSEGS IT_both (BOTH_at (rseq_z rsb)) NX0 AsanInit.LIMIT (XNM rsb (iotab_of C)) (XEm BSEGS (BOTH_at (rseq_z rsb)) NX0)
             (XBm BSEGS (BOTH_at (rseq_z rsb)) NX0 (iotab_of C)) 0%nat 400000%nat 5000%nat (pay_start ch C) (pkx (pshj p)) seed in
    (q, H, s, (Z.modulo (pfp p) 100000, lg, match s with Some _ => true | None => false end)).
  (* The shape a hole's rtree child checks to, from the child's own run (the rtree_ok shape of a leaf or a prefix
     node): a collected child can check to another shape than the released hole shape (the revised model can change
     what a child prints or exits with), so the emitted hole shape is the child's computed one (the released one where
     the child's run stops). Nothing is trusted: rtree_ok and the parent's class check re-check it. *)
  Definition hshapes (shs : list (nat * option shape)) (HR : list (nat * (shape * acs))) : list (nat * (shape * acs)) :=
    map (fun e => (fst e, (match lookupT shs (fst e) with Some (Some s) => s | _ => fst (snd e) end, snd (snd e)))) HR.
  Fixpoint rcol (ch : acs) (C : class) (t : rtree) : rtree * option shape * list rowN :=
    match t with
    | RLeaf p => let '(p', _, s, rw) := runnode C ch p [] in (RLeaf p', s, [rw])
    | RClass C' t' => let '(t'', s, rs) := rcol ch C' t' in (RClass C' t'', s, rs)
    | RPreS p HR RT =>
        let '(p', H, s, rw) := runnode C ch p (seedR HR) in
        let HR' := newR H HR in
        let '(RT', shs, rs) := (fix forest (RT : list (nat * rtree)) : list (nat * rtree) * list (nat * option shape) * list rowN :=
              match RT with
              | [] => ([], [], [])
              | (j, t') :: RT' =>
                  let '(F, shs, rs) := forest RT' in
                  match lkR HR' j with
                  | Some chj => let '(t'', s, r) := rcol chj C t' in ((j, t'') :: F, (j, s) :: shs, r ++ rs)
                  | None => ((j, t') :: F, shs, rs)
                  end
              end) RT in
        let HR'' := hshapes shs HR' in
        (RPreS p' HR'' RT', option_map (subst_holes (rs_of HR'')) s, rw :: rs)
    end.
  Definition rforest (HR' : list (nat * (shape * acs))) (C : class) (RT : list (nat * rtree)) : list (nat * rtree) * list (nat * (shape * acs)) * list rowN :=
    let '(F, shs, rs) :=
      fold_right (fun e acc => let '(F, shs, rs) := acc in
        match lkR HR' (fst e) with
        | Some chj => let '(t'', s, r) := rcol chj C (snd e) in ((fst e, t'') :: F, (fst e, s) :: shs, r ++ rs)
        | None => (e :: F, shs, rs)
        end) ([], [], []) RT in
    (F, hshapes shs HR', rs).
  Fixpoint tcol (ch : acs) (C : class) (t : mtree) : mtree * list rowN :=
    let mforest := fix mforest (HT' : list (nat * (nat * acs))) (PT : list (nat * mtree)) : list (nat * mtree) * list rowN :=
      match PT with
      | [] => ([], [])
      | (j, t') :: PT' =>
          let '(F, rs) := mforest HT' PT' in
          match lkT HT' j with
          | Some chj => let '(t'', r) := tcol chj C t' in ((j, t'') :: F, r ++ rs)
          | None => ((j, t') :: F, rs)
          end
      end in
    match t with
    | MLeaf L p => let '(p', _, _, rw) := runnode C ch p [] in (MLeaf L p', [rw])
    | MPre L p HT PT =>
        let '(p', H, _, rw) := runnode C ch p (seedT HT) in
        let HT' := newT H HT in
        let '(PT', rs) := mforest HT' PT in (MPre L p' HT' PT', rw :: rs)
    | MSplit q mid le gt =>
        let '(le', r1) := tcol ch (C ++ [(q, QMIN, mid)]) le in
        let '(gt', r2) := tcol ch (C ++ [(q, mid + 1, QMAX)]) gt in (MSplit q mid le' gt', r1 ++ r2)
    | MCase e mid le gt =>
        (* The mtree's [MCase] scrutinee holds variable INDICES as literals, exactly as plans and states do. A
           released tree's scrutinees are in the released numbering ([EVar 45]) while every collected state is in
           the revised one ([EVar 50] = [vsh 45]), so on an unshifted scrutinee [mcase_lo]/[mcase_hi] narrow a
           variable that does not denote and the branch they exist to decide stays undecided. [esc] shifts it:
           [esh] is [VarShift]'s own total function, the same one behind [ash] and [psh], so the scrutinee moves
           by the identical map as the states it is compared against. The sibling [MSplit] above splits by class
           QUANTITY and carries no variable literal, so it needs no shift.
           The shifted scrutinee goes into the EMITTED tree too: [mtree_ok] re-checks the collected tree against
           the revised states, so the emitted [MCase] carries the revised spelling. Nothing here is trusted. *)
        let e' := esc e in
        let '(le', r1) := tcol (mcase_lo ch e' mid) C le in
        let '(gt', r2) := tcol (mcase_hi ch e' mid) C gt in (MCase e' mid le' gt', r1 ++ r2)
    | MClass C' t' => let '(t'', rs) := tcol ch C' t' in (MClass C' t'', rs)
    | MEmpty L => (t, [])
    | MPreS L p HR PT =>
        let '(p', H, _, rw) := runnode C ch p (seedR HR) in
        let HR' := newR H HR in
        let '(PT', HR'', rs) := rforest HR' C PT in (MPreS L p' HR'' PT', rw :: rs)
    | MPreX L p HT PT HR RT =>
        let '(p', H, _, rw) := runnode C ch p (seedT HT ++ seedR HR) in
        let HT' := newT H HT in let HR' := newR H HR in
        let '(PT', r1) := mforest HT' PT in
        let '(RT', HR'', r2) := rforest HR' C RT in (MPreX L p' HT' PT' HR'' RT', rw :: r1 ++ r2)
    | MLoop _ _ _ _ _ _ _ => (t, [(-1, [], false)])
    end.
End TCol.
