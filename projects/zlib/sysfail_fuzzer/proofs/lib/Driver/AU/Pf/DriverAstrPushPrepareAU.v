(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PushCursorAccessA PushCursorLayoutA PushInputAreaA DriverAstrDeflateParamsCursorAU DriverAstrInflatePushInputAU DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
Import ListNotations. Local Open Scope Z_scope.
Module Access := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorAccessA.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.PushCursorLayoutA.
Module Frame := Layout.Frame.
Module Input := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushInputAU.
Section Prepare.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
 (slot:N) (hn:Z) (z:zstrm) (ds:deflate_state) (pv inp outp:Z) (bytes:list Z) (cap:N).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let seq:=Layout.writes F pv inp outp bytes cap.
Let dst:=Frame.write_fields seq m. Let intervals:=Frame.writes pv++[(sp,sp+88)].
Lemma effects : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> actx_siteA G -> fpA F R ->
 MemInvAc LR HP AI G R d s m c -> dinv d -> B.src13 d c slot hn z ds pv (wz hn) -> Input.buffers F m inp outp bytes ->
 MemInvAc LR HP AI G R d s dst c /\ presFA AI G (winVA G) m dst /\ Input.buffers F dst inp outp bytes /\
 mem_inv psegsAUS (Frame.write_fields (Layout.prefix F pv inp outp bytes) m) /\ Frame.stores seq m dst /\ munch intervals m dst /\ wmono psegsAUS m dst /\ mem_inv psegsAUS dst /\
 rw_cells psegsAUS dst pv [C8 (wz inp);C4 (wz (zlength bytes))] /\ rw_cells psegsAUS dst (pv+24) [C8 (wz outp);C4 (wz (Z.of_N cap))].
Proof.
 intros ctx top site fp closed di (_ & _ & small & _ & held & ptr) buffers. pose proof buffers as (ip & op & img & ceiling & away & in_cell & out_cell & size & typed & contents).
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA HP AI G R d s m c) by (exact (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) closed))).
 pose proof ordinary as (la & lbl & err & opened). pose proof opened as (_ & _ & _ & _ & _ & _ & (ha & lib) & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & stack & _).
 pose proof (Access.stream G R d s m c slot ds z pv ordinary small ltac:(now rewrite held) ptr) as (region & align & extent & (a & b & w & v & ni & ai & no & ao) & _).
 pose proof (Access.Block.ablk_lin _ _ region) as (image & positive & limit & _).
 pose proof ctx as (_ & floor & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
 assert (below:pv+112<=sp /\ ac_lo F<=sp /\ sp+88<=ac_sp F) by (unfold sp;lia).
 assert (writable:Forall (Frame.writable m) seq).
 { apply Forall_forall;intros f member;split;[apply (proj1 (Forall_forall _ _) (Layout.fits F pv inp outp bytes cap));exact member|].
   destruct (Layout.layout F pv inp outp bytes cap f member) as [field|range].
   - destruct field as [<-|[<-|[<-|[<-|[]]]]];cbn [fst snd csize];first [exact (proj2 ni)|exact (proj2 ai)|exact (proj2 no)|exact (proj2 ao)].
   - destruct f as [a0 value];cbn [fst snd] in *. destruct stack as (low & high & wr).
     change (0<=ac_lo F) in low;change (ac_sp F<=2^64) in high.
     split;[lia|]. split;[lia|]. intros i hit;apply (proj1 (wr (a0+i) ltac:(change (ac_lo F<=a0+i<ac_sp F);lia))). }
 assert (prefix_ok:mem_inv psegsAUS (Frame.write_fields (Layout.prefix F pv inp outp bytes) m)).
 { apply Frame.execute;[|exact valid]. unfold seq,Layout.writes in writable. now apply Forall_app in writable as [writable _]. }
 pose proof (proj1 (Frame.execute seq m writable valid)) as stored.
 destruct (Frame.mixed seq m pv inp (zlength bytes) outp (Z.of_N cap) sp (sp+88) ltac:(lia)
   (Layout.complete F pv inp outp bytes cap) (Layout.layout F pv inp outp bytes cap) writable valid) as (changed & mono & good & input & output).
 fold dst in stored,changed,mono,good,input,output. fold intervals in changed.
 assert (cw:exists ni ai no ao,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zs_curwA dst pv ni ai no ao) by (do 4 eexists;exact (Frame.fields _ _ _ _ _ _ input output)).
 assert (span:Forall (fun iv:Z*Z=>fst iv<snd iv /\ ((forall a,fst iv<=a<snd iv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA pv a) \/ (ac_lo G<=fst iv /\ snd iv<=ac_sp G))) intervals).
 { unfold intervals,Frame.writes;cbn [app]. repeat match goal with |- Forall _ (_::_) => apply Forall_cons | |- Forall _ [] => apply Forall_nil end.
   all: cbn [fst snd];split;[lia|].
   - left;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA;intros a0 hit;lia.
   - left;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.cur_ivlA;intros a0 hit;lia.
   - right;change (ac_lo F<=sp /\ sp+88<=ac_sp F);lia. }
 destruct (DriverAstrDeflateParamsCursorAU.cursors G R d s m dst c slot z ds hn pv intervals site closed di small held ptr changed mono good span cw) as [after keep].
 split;[exact after|]. split;[exact keep|]. split;[|exact (conj prefix_ok (conj stored (conj changed (conj mono (conj good (conj input output))))))].
 pose proof (PushInputAreaA.area G R d s m c la lbl err ha slot z ds hn pv inp 8192 opened lib small held ptr in_cell ltac:(lia) ltac:(lia)) as (_ & separate & _).
 assert (static:forall a0 w0,a0+8<=AddrAUS.img_hi -> rw_cells psegsAUS m a0 [C8 w0] -> rw_cells psegsAUS dst a0 [C8 w0]).
 { intros a0 w0 high cell. eapply rw_cells_transport;[exact cell|exact changed|exact mono|]. unfold Access.Block.AIMG_HI in image.
   cbn [intervals Frame.writes app disjoint_from cells_size csize];intuition lia. }
 refine (conj ip (conj op (conj img (conj ceiling (conj away (conj (static AddrAUS.d_sc_in _ ltac:(lia) in_cell) (conj (static AddrAUS.d_sc_out _ ltac:(lia) out_cell) (conj size (conj typed _))))))))).
 eapply bytes_at_transport;[exact contents|exact changed|]. unfold to_bytes;rewrite length_map. fold (zlength bytes).
 assert (apart:inp+8192<=pv \/ pv+112<=inp).
 { destruct (Z_le_dec inp pv);[pose proof (separate pv)|pose proof (separate inp)];unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA in *;intuition lia. }
 cbn [intervals Frame.writes app disjoint_from];intuition lia.
Qed.
End Prepare.
