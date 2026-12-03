(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg LibRepFullA LibRepInstA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReturnA.
Import ListNotations.
Local Open Scope Z_scope.

Local Lemma statics_frame m mx :
  statics_cellsA m /\ fa_ready1A m -> keepsA m mx statics_rngA -> statics_cellsA mx /\ fa_ready1A mx.
Proof.
  intros [((armed & value & cell) & (w1 & r1) & (w2 & r2) & (w3 & r3) & (w4 & r4)) ready] keep.
  assert (transfer : forall addr cs, Step.rw_cells DAUSImg.psegsAUS m addr cs ->
      (forall a,addr <= a < addr + Z.of_nat (cells_size cs) -> statics_rngA a) ->
      Step.rw_cells DAUSImg.psegsAUS mx addr cs).
  { intros addr cs cells inside. eapply LibRepAP.rw_cells_keepA;[exact cells|].
    intros a range hit;apply keep;[exact range|exact (inside a hit)]. }
  split;[split;[exists armed;split;[exact value|]|split;[exists w1|split;[exists w2|split;[exists w3|exists w4]]]]|];
    (apply transfer;[assumption|]);intros a hit;cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in hit;
    unfold statics_rngA;lia.
Qed.

Theorem after_file {rc:runConstT} AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s LB lbl FK ha la ps slot z lo pv inp outp cap hp input st hd m st' zr hd' d' s' R' ms' :
  A_infwStmt.infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s LB lbl FK ha lo pv inp outp cap hp input st hd m (((st',zr),hd'),d') s' R' ms' ->
  LibRepFullA.librepFullAH ha m d ps la lbl -> ArmSpecSA.dinv d -> (slot<16)%N ->
  let i:=N.to_nat slot in let old:=nthN slot (d_h d) h_empty in
  h_p old=Some (ZO_inf z st) -> nth i ps 0=pv ->
  let final:=InflatePushResult.file d' slot (h_n old) (zr_strm zr) st' (is_head st) hd' in
  let mx:=ms_mem ms' in
  ZtRepA.trepA mx (d_t final) la ha ->
  (forall a,ZtRepA.tfpA (d_t final) la ha a -> ZtRepA.tfpA (d_t d) la ha a) ->
  ZtInvU.ztinv final ->
  keepsA m mx (fun a=>statics_rngA a \/ exists j,(j<16)%nat /\ j<>i /\
    slot_fpA (bmapA (d_blocks d) lbl) (nth j ps 0) (nth j (d_h d) h_empty) a) ->
  exists nl, AMalloc_iface.AHEAP AI L R' (psa_m s') (map to_ablock (LB++nl++lbl)++FK) mx /\
    LibRepFullA.librepFullAH ha mx final ps la (nl++lbl).
Proof.
  intros native library invariant small i old selected word final mx table subset zt keep.
  destruct (@InflatePushReturnA.selected_from_post rc AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L R d s LB lbl FK ha la ps slot z lo pv inp outp cap hp input st hd m st' zr hd' d' s' R' ms'
    native library small selected word) as (nb & nl & allocated & blocklist & related & _ & _ & fresh & layout & heap & filed).
  fold final in blocklist,layout,filed. fold old in layout. fold mx in filed.
  destruct library as (statics & [_ slots] & blocks & ids & streams & arena & count & words & unique & _ & buffers).
  set (e:={|h_kind:=DslZlib.K_INF;h_p:=Some (ZO_inf (zr_strm zr) st');h_n:=h_n old|}).
  assert (old_obj:h_p (nth i (d_h d) h_empty)=Some (ZO_inf z st)) by
    (unfold old in selected;now rewrite nthN_nth in selected).
  assert (handles:d_h final=set_nth i (d_h d) e).
  { assert (same:d_h d'=d_h d) by exact (f_equal (@d_h _ _ _) allocated).
    unfold final,InflatePushResult.file,InflatePushResult.synchronize.
    destruct (is_head st=?0);cbn [d_h sd_h sd_t];now rewrite set_nthN_set_nth,same. }
  assert (room:(i<length (d_h d))%nat) by (unfold i;rewrite count;lia).
  assert (hit:nthN slot (d_h final) h_empty=e) by
    (rewrite nthN_nth,handles;apply nth_set_nth_same;exact room).
  rewrite hit in filed,layout. unfold old in layout. rewrite nthN_nth in layout.
  specialize (fresh invariant).
  exists nl. split;[exact heap|]. unfold LibRepFullA.librepFullAH,LibRepInstA.librepC_AH,librepAH,librepAx.
  split;[eapply statics_frame;[exact statics|intros a range inside;apply keep;[exact range|now left]]|].
  split;[split;[exact table|]|].
  - intros j short. rewrite handles. destruct (Nat.eq_dec j i) as [->|other].
    + rewrite nth_set_nth_same by exact room. now rewrite word.
    + rewrite nth_set_nth_other by exact other. rewrite blocklist.
      destruct LibRepFullA.rep_lawsA_full as (df & inf & dm & im & _ & _ & _ & _ & _ & _ & gf & gi & gr & gm & gim & grm & _).
      eapply LibRepAP.slot_repA_map;try eassumption.
      * eapply LibRepAP.slot_repA_frame;try eassumption;[apply slots;exact short|].
        intros a range inside;apply keep;[exact range|right;exists j;auto].
      * intros b member. apply LibRepAP.bmapA_app_new;[exact related|]. intro new.
        destruct (proj1 (in_map_iff fst (d_blocks d) b) (LibRepAP.slot_ids_inA _ _ j b ids member))
          as (x & same & previous). exact (fresh b x new previous same).
  - split;[rewrite blocklist;now apply LibRepAP.lbl_relA_app|].
    split.
    + rewrite blocklist,map_app,handles.
      pose proof (LibRepAP.slots_blksA_set_nth (d_h d) i e room) as perm.
      apply Permutation_app_inv_r with (l:=obj_blksA (h_p (nth i (d_h d) h_empty))).
      etransitivity;[apply Permutation_app_tail,Permutation_app_head;exact ids|].
      symmetry. etransitivity;[exact perm|].
      etransitivity;[apply Permutation_app_head;symmetry;exact layout|].
      rewrite app_assoc;apply Permutation_app_tail,Permutation_app_comm.
    + split.
      * intros j a short live inside post. apply subset in post. apply (streams j a short);try assumption.
        rewrite handles in live. destruct (Nat.eq_dec j i) as [->|other].
        -- right;exists z,st;exact old_obj.
        -- now rewrite nth_set_nth_other in live by exact other.
      * split;[exact arena|]. split;[now rewrite handles,length_set_nth|]. split;[exact words|].
        split.
        -- intros j k bj bk distinct hj hk fds. apply (unique j k bj bk distinct).
           all: rewrite handles in hj,hk,fds.
           ++ destruct (Nat.eq_dec j i) as [->|other];[rewrite old_obj;discriminate|now rewrite nth_set_nth_other in hj by exact other].
           ++ destruct (Nat.eq_dec k i) as [->|other];[rewrite old_obj;discriminate|now rewrite nth_set_nth_other in hk by exact other].
           ++ destruct (Nat.eq_dec j i) as [->|dj];[intros [(fd & same) _];rewrite old_obj in same;discriminate|].
              destruct (Nat.eq_dec k i) as [->|dk];[intros [_ (fd & same)];rewrite old_obj in same;discriminate|].
              now rewrite !nth_set_nth_other in fds by assumption.
        -- split;[exact zt|]. intros j a bytes short raw inside post. apply subset in post.
           rewrite handles in raw. destruct (Nat.eq_dec j i) as [->|other].
           ++ rewrite nth_set_nth_same in raw by exact room. destruct raw as [bad|bad];discriminate.
           ++ rewrite nth_set_nth_other in raw by exact other. exact (buffers j a bytes short raw inside post).
Qed.
