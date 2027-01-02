(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileTakeModelA SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_take.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module K:=ArmKitM1SA. Module O:=SA_A28_proof.
Definition result (d:DS):=K.takeDA 256 d.
Definition offset (d:DS) c:=H_u16.u16_pc c (to_bytes(d_prog d)).
Definition width (d:DS) c:=H_take.take_w c (to_bytes(d_prog d)) 256.
Section Input.
Variables (hp:option zobj -> Z -> Prop)(pay cfg v:Z)(d:DS)(c:vmc).
Let bs:=to_bytes(d_prog d). Let pc:=offset d c. Let w:=width d c. Let dx:=snd(result d). Let out:=fst(result d).
Lemma read : vm_rel hp pay cfg d c -> vm_wf d -> u8_pre v c bs ->
 dx=sd_pc d (pc+w) /\ vm_rel hp pay cfg dx (set_pc c (pc+w)) /\ vm_wf dx /\
 d_pc d<=pc+w<=d_fe d /\ 0<=w<=256 /\ (0<w -> pc<mv_frame_end c) /\
 Z.of_nat (length out)=w /\ to_bytes out=firstn (Z.to_nat w) (skipn (Z.to_nat pc) bs) /\ Forall (fun a=>0<=a<256) out.
Proof.
 intros rel wf pre. destruct (FileTakeModelA.take_sim_max hp pay cfg 256 d c rel wf ltac:(lia)) as (bytes & related & valid & keep).
 change (vm_rel hp pay cfg dx (set_pc c (pc+w))) in related. change (vm_wf dx) in valid.
 change (to_bytes out = firstn (Z.to_nat w) (skipn (Z.to_nat pc) bs)) in bytes.
 assert (end_eq:dx=sd_pc d (pc+w)).
 { unfold dx,result. rewrite O.takeDA_sdpc28A at 1. destruct related as (_ & _ & cur & _).
   change (pc+w=d_pc dx) in cur. rewrite <- cur;reflexivity. }
 pose proof pre as (WFC & ALC & VP & VB & PL & CUR & END & PP & SEP).
 pose proof (H_u16.u16_bounds (mv_frame_end c) bs (mv_pc c) ltac:(lia)) as (UV & UP).
 assert (pcr:mv_pc c<=pc<=mv_frame_end c) by (unfold pc,offset,H_u16.u16_pc;fold bs;lia).
 assert (bound:0<=w<=256 /\ (0<w -> pc+w<=mv_frame_end c)).
 { unfold w,width,H_take.take_w;cbv zeta;fold bs. change (H_u16.u16_pc c bs) with pc.
   destruct (Z.ltb_spec pc (mv_frame_end c));[|lia]. pose proof (Z.mod_pos_bound (H_u16.u16_val c bs) (256+1) ltac:(lia));lia. }
 pose proof (wf_pc _ WFC) as pc_nonnegative. unfold zu64 in pc_nonnegative.
 assert (count:Z.of_nat(length out)=w).
 { assert (len:length(to_bytes out)=Z.to_nat w).
   { rewrite bytes,length_firstn,length_skipn. destruct (Z.eq_dec w 0) as [->|nz];[reflexivity|].
     specialize (proj2 bound ltac:(lia));lia. }
   unfold to_bytes in len;rewrite length_map in len;lia. }
 pose proof rel as (_ & _ & pc0 & _ & fe0 & _). split;[exact end_eq|]. split;[exact related|]. split;[exact valid|].
 split;[destruct (Z.eq_dec w 0) as [->|nz];[lia|specialize (proj2 bound ltac:(lia));lia]|].
 split;[exact (proj1 bound)|]. split;[intros pos;specialize (proj2 bound pos);lia|].
 split;[exact count|]. split;[exact bytes|apply K.takeD_bytes;exact (vw_prog _ wf)].
Qed.
End Input.
