(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PushPrepareA DeflateParamsWriteA PushCarryA PushSpillsA PushStatusWalkA PushReadyA PushClearA .
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Prep:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushPrepareA. Module Layout:=Prep.Layout. Module Frame:=Layout.Frame.
Module S:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushCarryA. Module Walk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushStatusWalkA.
Module Saved:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PushSpillsA. Module Lib:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
Section Setup.
Context {rc:runConstT} (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc) (sv:list word)
 (slot:N) (hn:Z) (z:zstrm) (ds:deflate_state) (pv inp outp:Z) (bytes:list Z) (cap:N).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let fs:=Layout.writes F pv inp outp bytes cap. Let dst:=Frame.write_fields fs m.
Lemma prepared resv : B.ctx13 resv F FB sv -> B.st13c LR HP AI F FB R d s m c sv (wz hn) -> dinv d -> B.src13 d c slot hn z ds pv (wz hn) ->
 MemInvAc LR HP AI G R d s dst c -> Frame.stores fs m dst ->
 pv+112<=sp /\ S.Frame.saved F FB sv dst /\ presFA AI G (winVA G) m dst.
Proof.
 intros (ok & top & fake & len & _) (fp & closed & ((lo & mid & real) & _) & fk) di (_ & _ & small & number & held & ptr) after trace.
 assert (ordinary:MemInvAc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA HP AI G R d s dst c) by (exact after).
 pose proof (Prep.Access.stream G R d s dst c slot ds z pv ordinary small ltac:(now rewrite held) ptr) as (block & _ & _ & (a & b & x & y & ai & bi & xo & yo) & _).
 pose proof (Prep.Access.Block.ablk_lin _ _ block) as (_ & _ & atop & _). pose proof ok as (_ & floor & reserve & _).
 assert (below:pv+112<=sp /\ ac_lo F<=sp /\ sp+88<=ac_sp F) by (unfold sp,ARM_STACK_A,SA_DS_FRAME in *;lia).
 destruct (Frame.effects fs m dst trace) as (changed & mono).
 split;[lia|]. split.
 - destruct (S.Frame.split_frame F FB lo mid sv m real) as (old & links). exists old. eapply rw_cells_transport;[exact links|exact changed|exact mono|].
   unfold fs,Layout.writes,Layout.prefix,Layout.last. cbn [app map Frame.window disjoint_from fst snd csize].
   unfold sp in *;repeat split;first [exact I|right;lia].
 - assert (cw:exists ni av no ao,Lib.zs_curwA dst pv ni av no ao) by (exists a,b,x,y;split;[change (rw_cells psegsAS dst (pv+0) [C8 a]);now rewrite Z.add_0_r|exact (conj bi (conj xo yo))]).
   assert (span:Forall (fun iv:Z*Z=>fst iv<snd iv /\ ((forall a,fst iv<=a<snd iv -> Lib.cur_ivlA pv a) \/ (ac_lo G<=fst iv /\ snd iv<=ac_sp G))) (map Frame.window fs)).
   { unfold fs,Layout.writes,Layout.prefix,Layout.last. cbn [map app Frame.window fst snd csize].
     repeat match goal with |- Forall _ (_::_)=>apply Forall_cons | |- Forall _ []=>apply Forall_nil end.
     all: cbn [Frame.window fst snd csize];split;[lia|first [left;unfold Lib.cur_ivlA;intuition lia|right;change (ac_lo G) with (ac_lo F);change (ac_sp G) with (ac_sp F);unfold sp in *;lia]]. }
   assert (good:mem_inv psegsAS dst) by (eapply (S.C.minvc_meminv23 LR HP AI G R d s dst c);exact after).
   exact (proj2 (DeflateParamsWriteA.cursors G R d s m dst c slot z ds hn pv (map Frame.window fs) (actx_site_pushA F FB ok fake) closed di small held ptr changed mono good span cw)).
Qed.
Lemma suffix mr mx m1 :
 actx_okA F -> ac_lo F<=sp-16 -> (slot<16)%N -> S.Frame.saved F FB sv dst ->
 (forall a cs,sp<=a -> rw_cells psegsAS dst a cs -> rw_cells psegsAS mr a cs) ->
 munch [(V_A F+24*Z.of_N slot+208,V_A F+24*Z.of_N slot+216)] mr mx -> wmono psegsAS mr mx -> munch (Walk.writes F) mx m1 -> wmono psegsAS mx m1 ->
 S.Frame.saved F FB sv m1.
Proof.
 intros ok depth small (mid & links) stable mark mono local wm. exists mid.
 pose proof (SA_A16_sites.v_below16 F (actx_okA_site F ok)) as vm;unfold VSIZE,SA_V_SIZE in vm.
 pose proof (stable (sp+88) (S.Frame.links FB mid sv) ltac:(lia) links) as native.
 assert (marked:rw_cells psegsAS mx (sp+88) (S.Frame.links FB mid sv)).
 { eapply rw_cells_transport;[exact native|exact mark|exact mono|]. cbn [disjoint_from];unfold sp in *;intuition lia. }
 eapply rw_cells_transport;[exact marked|exact local|exact wm|]. unfold Walk.writes;cbn [disjoint_from];unfold sp in *;intuition lia.
Qed.
Lemma spills mx m1 : Saved.slots F pv bytes mx -> munch (Walk.writes F) mx m1 -> wmono psegsAS mx m1 ->
 rw_cells psegsAS m1 (sp+56) [C8 (wz (pv+8))] -> PushClearA.spills F pv m1.
Proof.
 intros (_ & in_count & out_count & avail & out_ptr & in_ptr & next_out) changed mono next_in.
 unfold PushClearA.spills;cbn zeta. repeat lazymatch goal with |- _ /\ _=>split end.
 all:first [exact next_in|eapply rw_cells_transport;[eassumption|exact changed|exact mono|];
   unfold Walk.writes;cbn [disjoint_from cells_size csize];unfold sp in *;intuition lia].
Qed.
End Setup.
