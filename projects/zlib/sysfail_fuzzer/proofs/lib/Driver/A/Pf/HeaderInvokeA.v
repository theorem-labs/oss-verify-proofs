(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require HeaderAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require HeaderHeapA HeaderCellsA HeaderWritesA HeaderPreparedA StreamAccessA SA_A18_proof DeflateDictionaryCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP ShadowKitA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_ighStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Import ListNotations. Local Open Scope Z_scope.
Section Call.
Context {rc:runConstT}.
Variables (F:actxA)(FB:Z)(R:footprint)(s:PStateA)(m:mem)(p:aptrA)(pre base lb:list(aptrA*Z*Z))(hb:Z)(d:DS)
 (c:vmc)(er:word)(ha:Z->option Z)(slot:N)(hn:Z)(z:zstrm)(st:inflate_state)(pv:Z)(h:gz_header).
Let G:=arm_ctxA F FB. Let la:=pre++(p,hb-16,96)::base. Let live:=ac_lb G++la++lb.
Let id:=zt_next_hid (d_t d). Let lm:=LibRepA.bmapA (d_blocks d) lb.
Let next:=HeaderPreparedA.d2 d h.
Variable resv:list(Z*Z).
Variable sv:list word.
Hypotheses (ctx0:SA_A18_proof.ctx18 resv F FB sv)(fp:fpA F R)
 (open0:MemInvAo (LibRepFullA.librepFullAH ha) HP AI G R next s m c la lb er)
 (src:SA_A18_proof.src18 d c slot hn z st pv (wz hn))
 (stream:exists b,In b base /\ ab3_addr b+16=pv /\ 128<=ab3_size b)
 (pin:ha id=Some hb)(positive:0<id)
 (done:rw_cells psegsAS m (hb+72) [C4(wz 0)]).
Lemma enter rcw pe pc me mn mc t0 t1 t2 a2 a5 a6 a7 t3 t4 t5 t6 FR fc : frm0 fc ->
 evtFA psegsAS R (A_ighStmt.igh_postA AI (wz SA18_RET_IGH) (wz(ac_s1 F)) (wz(ac_gp F)) (wz RATP_A)
  (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz(V_A F)) rcw (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB)
  (ac_L G) R s live (ac_fk G) lm ha (ac_lo F) pv hb id z st h (wz 0) m)
 (MS (arm_regsSA F FB rcw (wz SA18_RET_IGH) (wz(ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz hb) a2 (wz pe) (wz pc) a5 a6 a7 (wz hb) (wz pc) (wz me) (wz mc) (wz mn) (wz SHB) t3 t4 t5 t6) FR (wz AddrAS.f_inflateGetHeader) fc None m (seg_rom psegsAS)).
Proof.
 intros FC. pose proof ctx0 as (ctx & top & fake & len & _). pose proof ctx as (al & floor & depth & up & ceiling & _ & _ & topL & _).
 pose proof open0 as (_ & _ & _ & _ & _ & heap & (_ & (_ & slots) & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stk & _ & rt & sh & _).
 pose proof fp as (sr & ss & ir & ii & _). pose proof (@ATOP_lo rc) as min. pose proof (@ATOP_hi rc) as max.
 pose proof src as (pbound & _ & bound & _ & ih & ip).
 pose proof (slots (N.to_nat slot) ltac:(lia)) as native. change (d_h next) with (d_h d) in native. rewrite <- !KitFacts.nthN_nth,ih,ip in native.
 destruct native as (_ & _ & _ & native). change (d_blocks next) with (d_blocks d) in native.
 pose proof (HeaderHeapA.geometry G R s m p hb pre base lb heap) as (positiveh & htop & halign & hsh & _ & _ & _ & _ & hr & hrs).
 destruct stream as ([[pb ab] sz] & member & baseptr & bsz). change (ab+16=pv) in baseptr;change (128<=sz) in bsz.
 assert (inside:In (pb,ab,sz) live) by (unfold live;apply in_or_app;right;apply in_or_app;left;unfold la;apply in_or_app;right;now right).
 pose proof (blkA_range AI _ _ _ _ _ _ _ _ heap inside) as (br & _ & stop). change (ab+sz<=ATOP) in stop.
 pose proof (StreamAccessA.slice _ _ _ _ _ pb ab sz pv 112 heap (In_LBa_l _ _ _ _ inside) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & pr & ps).
 assert (sb:bv_unsigned(wz(ac_s1 F))=ac_s1 F).
 { rewrite Z_to_bv_unsigned,bv_wrap_small;[reflexivity|unfold bv_modulus,ARM_STACK_A,SA_DS_FRAME,ATOP_MIN in *;lia]. }
 assert (hi:In (to_ablock(p,hb-16,96)) (LBa G la lb)) by (apply In_LBa_l,in_or_app;right;apply in_or_app;left;unfold la;apply in_or_app;right;now left).
 pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ heap hi) as (_ & (hbase & _ & _ & _) & _).
 pose proof (ABase.ablk_lin _ _ hbase) as (img & _). change (ABase.AIMG_HI<=hb-16) in img.
 unfold arm_regsSA. eapply (HeaderAsan.header AI (ac_L G) R s live (ac_fk G) lm ha m).
 all:try rewrite sb.
 - exact heap.
 - exact mi.
 - exact rt.
 - apply (proj1 (Frame.stk_split psegsAS m (ac_lo F) (ac_s1 F) (ac_sp F) stk ltac:(unfold ARM_STACK_A,SA_DS_FRAME in *;lia))).
 - exact floor.
 - unfold HIGHMEM_LO,ATOP_MIN in *;lia.
 - unfold A_ighStmt.IGH_STACK_A,ARM_STACK_A,SA_DS_FRAME in *;lia.
 - change (ac_s1 F<=ABase.al_top(ac_L F));unfold SA_DS_FRAME in *;lia.
 - unfold SA_DS_FRAME in *;Z.div_mod_to_equations;lia.
 - unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAS m (ac_sp F-131072) 131072);[| | | | |exact sh];
     unfold A_ighStmt.IGH_STACK_A,ARM_STACK_A,SA_DS_FRAME,ATOP_MIN,ATOP_MAX in *;lia.
 - reflexivity.
 - vm_compute;reflexivity.
 - exact FC.
 - exact native.
 - intros k b loc. unfold live;apply in_or_app;right;apply in_or_app;right;eapply LibRepAP.bmapA_In;exact loc.
 - exists (pb,ab,sz);split;[exact inside|change (ab<=pv /\ pv+112<=ab+sz);lia].
 - left;lia.
 - exact positive.
 - exact pin.
 - exact positiveh.
 - exact done.
 - eapply DeflateDictionaryCallA.shz0_byteDS;[| | | |exact hsh];unfold ATOP_MAX in *;lia.
 - change (ABase.ablk (hb-16) (hb-16+96)) in hbase. unfold amem_rng,HIGHMEM_LO,SHB,ABase.ablk,ABase.KLS,ABase.AIMG_HI,ATOP_MAX in *;lia.
 - unfold ABase.AIMG_HI in img;lia.
 - left;lia.
 - exists (p,hb-16,96);split;[unfold live;apply in_or_app;right;apply in_or_app;left;unfold la;apply in_or_app;right;now left|change (hb-16<=hb /\ hb+80<=hb-16+96);lia].
 - intros a wa. split.
   + pose proof (HeaderWritesA.except_head F FB R s m p hb pre base lb heap (pb,ab,sz) ltac:(apply in_or_app;right;apply in_or_app;right;apply in_or_app;now left)) as D.
     change (ab+sz<=hb-16 \/ hb+80<=ab) in D. unfold LibRepA.fp_strmA;lia.
   + intros (k & b & owned & loc & atb). pose proof (LibRepAP.bmapA_In _ _ _ _ loc) as ib.
     pose proof (HeaderWritesA.except_head F FB R s m p hb pre base lb heap b ltac:(apply in_or_app;right;apply in_or_app;right;apply in_or_app;now right)) as D. lia.
 - exact sr.
 - exact ss.
 - exact ir.
 - exact ii.
 - exact pr.
 - rewrite (ShzArithA.nshz_val pv 112 ltac:(lia) ltac:(lia)). eapply ExecF.rng_sub;[exact ps| |];unfold CalleeF6a.win_shad_rng,AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,shadow_of,SHB in *;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia.
 - intros a (k & [[bq ba] bz] & owned & loc & atb). pose proof (LibRepAP.bmapA_In _ _ _ _ loc) as ib.
   assert (inb:In (bq,ba,bz) live) by (unfold live;apply in_or_app;right;apply in_or_app;now right).
   change (ba<=a<ba+bz) in atb. pose proof (StreamAccessA.slice _ _ _ _ _ bq ba bz a 1 heap (In_LBa_l _ _ _ _ inb) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & r & w).
   split;[exact r|]. eapply ExecF.rng_sub;[exact w| |];unfold CalleeF6a.win_shad_rng,AsanEmbed.shad,AsanEmbed.shlen,AsanEmbed.ASHOFF,shadow_of,SHB in *;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia.
 - eapply ExecF.rng_sub';[exact hr|];lia.
 - eapply ExecF.rng_sub';[exact hrs|];rewrite !ShzArithA.shadow_of_div;Z.div_mod_to_equations;lia.
Qed.
End Call.
