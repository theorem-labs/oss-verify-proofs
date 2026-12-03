(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCursorFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorFrameA.
Section Layout.
Context (F:actxA) (pv inp outp:Z) (bytes:list Z) (cap:N).
Let sp:=ac_s1 F. Let size:=zlength bytes. Let count:=Z.of_N cap.
Definition prefix : list (Z*cell) := [(pv,C8 (wz inp));(sp+64,C8 (wz (shadow_of (pv+8))));(pv+8,C4 (wz size));(sp+24,C8 (wz size));(sp+32,C8 (wz (shadow_of (pv+24))));(sp+40,C8 (wz (shadow_of pv)));(sp+48,C8 (wz (pv+24)));(pv+24,C8 (wz outp));(sp+56,C8 (wz (shadow_of (pv+32))))].
Definition last : list (Z*cell) := [(pv+32,C4 (wz count));(sp+72,C8 (wz (pv+32)))].
Definition writes := prefix++last.
Lemma append m : Frame.write_fields writes m=Frame.write_fields last (Frame.write_fields prefix m).
Proof. reflexivity. Qed.
Let cursors:=Frame.cursor_fields pv inp size outp count.
Lemma complete : incl cursors writes.
Proof. intros f member;cbn [cursors Frame.cursor_fields In] in member. repeat destruct member as [<-|member];cbn [writes prefix last app In];tauto. Qed.
Lemma fits : Forall (fun f=>cell_wf (snd f)) writes.
Proof. repeat constructor. Qed.
Lemma layout f : In f writes -> In f cursors \/ sp<=fst f /\ fst f+Z.of_nat (csize (snd f))<=sp+88.
Proof. intro member;cbn [writes prefix last app In] in member.
  repeat match type of member with _ \/ _ => destruct member as [<-|member] | False => contradiction end;
    first [left;cbn [cursors Frame.cursor_fields In];tauto|right;cbn [fst snd csize];lia]. Qed.
End Layout.
