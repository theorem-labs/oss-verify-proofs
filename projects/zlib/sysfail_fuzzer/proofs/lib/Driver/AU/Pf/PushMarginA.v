(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require QueryAccessA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hinsPfA A_hsiteS LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Section Staged.
Context {rc:runConstT}.
Variables (F:actxA) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (LA LBL:list (aptrA*Z*Z)) (er:word)
 (HA:Z->option Z) (idx:N) (z:zstrm) (ist:deflate_state) (h pv dp n:Z).
Lemma area : MemInvAo LR HP AI F R d s m c LA LBL er -> LibRepFullA.librepFullAH HA m d (pws c) LA LBL ->
 (idx<16)%N -> nthN idx (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some(ZO_def z ist);h_n:=h|} -> nthN idx (pws c) 0=pv ->
 rw_cells psegsAUS m AddrAUS.d_sc_in [C8(wz dp)] -> 0<=dp<2^64 -> 0<=n<=8192 ->
 (exists p,In (p,dp-16,8208) (ac_lb F++LA++LBL) /\ AddrAUS.img_hi<=dp-16 /\ dp+8192<=ATOP) /\
 (forall a,dp-1<=a<dp+n -> ~fp_strmA pv a /\ ~fp_blksA (bmapA (d_blocks d) LBL) (def_blksA ist) a) /\
 A_irwStmt.slice_okIA R m dp (Z.max 1 n).
Proof.
 intros (_ & _ & _ & _ & scr & heap & _) (_ & (_ & slots) & _) bound slot ptr saved range nrange.
 destruct scr as (u1 & u2 & u3 & u4 & pre & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3 & layout
   & c1 & c2 & c3 & c4 & rest).
 assert (blk:In (p1,a1,8208) (ac_lb F++LA++LBL)) by (apply in_or_app;right;apply in_or_app;left;rewrite layout;apply in_or_app;right;cbn;tauto).
 pose proof (blkA_range AI _ _ _ F LA LBL m _ heap blk) as (safe & _ & hi).
 change (ABase.ablk a1 (a1+8208)) in safe;change (a1+8208<=ATOP) in hi.
 pose proof (ABase.ablk_lin _ _ safe) as (lt & _).
 pose proof (@ATOP_hi rc) as limit.
 assert (where_:dp=a1+16).
 { pose proof (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ saved c1) as words.
   apply (f_equal bv_unsigned) in words;rewrite !MState.unsigned_lit in words by (unfold ABase.AIMG_HI in lt;lia);exact words. }
 subst dp. assert (tail:scr_tailA LA=[(p3,a3,32784);(p2,a2,16400);(p1,a1,8208)]).
 { unfold scr_tailA;rewrite layout,length_app. cbn [length]. replace (length pre+4-3)%nat with (length pre+1)%nat by lia.
   rewrite skipn_app,skipn_all2 by lia;replace (length pre+1-length pre)%nat with 1%nat by lia;reflexivity. }
 assert (input_tail:In (p1,a1,8208) (scr_tailA LA)) by (rewrite tail;cbn;tauto).
 assert (whole:forall b,In b (ac_lb F++lib_arenaA LA++LBL) -> a1+8208<=ab3_addr b \/ ab3_addr b+ab3_size b<=a1).
 { intros b hb. assert (live:In b (ac_lb F++LA++LBL)).
   { apply in_app_or in hb as [own|more];[apply in_or_app;left;exact own|]. apply in_app_or in more as [lib|extra];
     apply in_or_app;right;apply in_or_app;[left;exact (In_lib_arenaA _ _ lib)|right;exact extra]. }
   pose proof (scr_neqA AI _ _ _ F LA LBL m _ _ heap input_tail (in_or_app _ _ _ (or_introl (in_map _ _ _ hb)))) as distinct.
   exact (blkA_disjoint AI _ _ _ F LA LBL m _ _ heap (In_LBa_l _ _ _ _ blk) (In_LBa_l _ _ _ _ live) distinct). }
 pose proof (slots (N.to_nat idx) ltac:(lia)) as st;rewrite <-!nthN_nth,slot,ptr in st.
 destruct st as (_ & _ & (stblk & member & base & sz) & _).
 split;[exists p1;replace (a1+16-16) with a1 by lia;split;[exact blk|unfold ABase.AIMG_HI in lt;lia]|].
 split.
 - intros x rx;split.
   + intros stream. pose proof (whole stblk
     (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (LibRepAP.pay_arenaA_sub _ _ member)))))) as apart.
     unfold fp_strmA in stream;lia.
   + intros (id & b & _ & loc & atb).
     pose proof (whole b
       (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (LibRepAP.bmapA_In _ _ _ _ loc)))))) as apart.
     lia.
 - intros k len kl kh pos;apply (QueryAccessA.slice F R (psa_m s) m LA LBL heap (p1,a1,8208) (In_LBa_l F LA LBL _ blk));unfold ab3_addr,ab3_size;cbn;lia.
Qed.
End Staged.
