(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts GzBytesL GzReadRunPf GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdModelU GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailTransferAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation sys := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sys_read.

Definition filed g bo oo bytes ag ef :=
  gz_set_have (count bytes) (gz_set_out (Some (bo,GzReadM.write_at oo 0 bytes))
    (gz_set_eof ef (gz_set_again ag (gz_set_next 0 g)))).

Lemma load_bytes f sy er fd len acc :
  GzLoadKitP.load_run f fd len acc sy er=GzLdModelU.load_pure f sy er fd len acc.
Proof.
  revert sy er acc;induction f as [|f IH];intros;[reflexivity|]. cbn [GzLoadKitP.load_run GzLdModelU.load_pure].
  destruct (sys sy er fd (Z.min (len-count acc) GzReadM.GZ_LOAD_MAX) false) as [[[r e] bytes] sy'].
  destruct (r<=?0),(count acc+r<?len);first [reflexivity|apply IH].
Qed.

Lemma output m lm g bo oo bytes ag ef obj spare :
  let h:=filed g bo oo bytes ag ef in let out:=ab3_addr obj in let cap:=count oo in
  gz_mode g=GZ_READ -> lm bo=Some obj -> cap<=ab3_size obj -> count bytes<=cap ->
  rw_cells psegsAUS m out [CB (length bytes) (octets bytes)] ->
  rw_cells psegsAUS m (out+count bytes) [CB (Z.to_nat (cap-count bytes)) spare] -> GzLeafStateAU.blk_shA m out cap ->
  GzLeafStateAU.buf_okA m lm (gz_out h) out (fst (gz_out_live h)) (snd (gz_out_live h)).
Proof.
  intros h out cap mode known extent size filled tail shadow.
  assert (window:gz_out_live h=(0,count bytes)).
  { unfold gz_out_live. change (gz_mode h) with (gz_mode g);rewrite mode,Z.eqb_refl.
    change (gz_have h) with (count bytes);change (gz_next h) with 0. destruct (0<?count bytes) eqn:used;
      [rewrite Z.add_0_l;reflexivity|apply Z.ltb_ge in used;assert (count bytes=0) by lia;rewrite H;reflexivity]. }
  rewrite window. change (gz_out h) with (Some (bo,GzReadM.write_at oo 0 bytes)). cbn [GzLeafStateAU.buf_okA fst snd].
  rewrite GzBytesL.len_write_at.
  split;[exists obj;exact (conj known (conj eq_refl extent))|]. split;[lia|]. split;[exact size|]. split;[|exact shadow].
  exists [],spare. replace (Z.to_nat (count bytes-0)) with (length bytes) by lia.
  replace (length oo-Z.to_nat (count bytes))%nat with (Z.to_nat (cap-count bytes)) by (unfold cap;lia).
  pose proof (GzReadFacts.write_at_slice0 oo 0%nat bytes ltac:(unfold cap in size;lia)) as contents.
  cbn [firstn app Nat.add] in contents. rewrite contents.
  change (rw_cells psegsAUS m out ([CB 0 []]++[CB (length bytes) (octets bytes)]++[CB (Z.to_nat (cap-count bytes)) spare])).
  apply GzUngetcFrameA.gzua_cells_join;[rewrite <- (length_map (Z_to_bv 8) bytes) in filled;exact (proj1 (GzipAvailTransferAU.parts m out (octets bytes) 0 ltac:(lia) filled))|].
  change (rw_cells psegsAUS m (out+0) ([CB (length bytes) (octets bytes)]++[CB (Z.to_nat (cap-count bytes)) spare]));rewrite Z.add_0_r.
  apply GzUngetcFrameA.gzua_cells_join;[exact filled|]. change (rw_cells psegsAUS m (out+Z.of_nat (length bytes+0)) [CB (Z.to_nat (cap-count bytes)) spare]);now rewrite Nat.add_0_r.
Qed.

Local Ltac chunks m :=
  repeat match goal with H:rw_cells _ m ?a (?l++?r) |- _ =>
    let x:=fresh "portion" in let y:=fresh "tail" in
    pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ H) as x;
    pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ H) as y;clear H end.

Lemma fields m final p g bo oo bytes ag ev pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let cs:=fun h ptr=>gz_cells h pa ma ia oa ptr st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  gz_mode g=GZ_READ -> rw_cells psegsAUS m p (cs g nx) -> wmono psegsAUS m final ->
  (forall a,p<=a<p+248 -> ~(p<=a<p+4 \/ p+8<=a<p+16 \/ p+76<=a<p+80 \/ p+88<=a<p+92) ->
      final (wa a)=m (wa a)) ->
  rw_cells psegsAUS final p [c4 (count bytes)] -> rw_cells psegsAUS final (p+8) [c8 oa] ->
  rw_cells psegsAUS final (p+76) [c4 ag] -> rw_cells psegsAUS final (p+88) [c4 ev] ->
  rw_cells psegsAUS final p (cs (filed g bo oo bytes ag ev) oa).
Proof.
  intros cs mode old wm same c0 c8 c76 c88.
  set (middle:=firstn 11 (skipn 3 (cs g nx))). set (last:=skipn 17 (cs g nx)).
  set (start:=[GzStateP.c8 (pick (gz_rd g) (gz_start g) st)]).
  change (rw_cells psegsAUS m p ([c4 (gz_have g)]++[CB 4 pad1]++[GzStateP.c8 (if gz_next_live g then oa+gz_next g else nx)]++
    middle++[c4 (gz_again g)]++start++[c4 (pick (gz_rd g) (gz_eof g) ef)]++last)) in old.
  set (h:=filed g bo oo bytes ag ev).
  unfold cs at 1. cbn [gz_cells h filed gz_set_have gz_set_out gz_set_eof gz_set_again gz_set_next
    gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_start gz_past gz_level gz_strategy gz_reset gz_finish
    gz_skip gz_err gz_avail_in gz_next_in gz_next_out gz_avail_out gz_next gz_have gz_again gz_eof gz_rd gz_has_def gz_strm].
  change (rw_cells psegsAUS final p ([c4 (count bytes)]++[CB 4 pad1]++[GzStateP.c8 (if gz_next_live (filed g bo oo bytes ag ev) then oa+0 else oa)]++
    middle++[c4 ag]++start++[c4 (pick (gz_rd g) ev ef)]++last)).
  assert (read:gz_rd g=true) by (unfold gz_rd;rewrite mode;apply Z.eqb_refl).
  change (pick (gz_rd g) ev ef) with (if gz_rd g then ev else ef). rewrite read,Z.add_0_r.
  assert (sameptr:(if gz_next_live (filed g bo oo bytes ag ev) then oa else oa)=oa) by (destruct (gz_next_live (filed g bo oo bytes ag ev));reflexivity). rewrite sameptr. change (rw_cells psegsAUS final p
    ([c4 (count bytes)]++[CB 4 pad1]++[GzStateP.c8 oa]++middle++[c4 ag]++start++[c4 ev]++last)).
  all: chunks m;
    assert (keep:forall a sz z, 0<=a-p -> a+sz<=p+248 ->
      (a+sz<=p \/ p+4<=a) -> (a+sz<=p+8 \/ p+16<=a) -> (a+sz<=p+76 \/ p+80<=a) ->
      (a+sz<=p+88 \/ p+92<=a) -> Z.of_nat (cells_size z)=sz -> rw_cells psegsAUS m a z -> rw_cells psegsAUS final a z)
      by (intros a sz z first end_ x y u v extent before;eapply GzStateP.rw_cells_agree;[exact before|exact wm|
        rewrite extent;intros q hit;apply same;clear -hit first end_ x y u v;intuition lia]).
  all: repeat apply GzUngetcFrameA.gzua_cells_join.
  all: match goal with |- rw_cells _ _ ?a ?z =>
    first [exact c0|replace a with (p+8) by (cbn [cells_size csize GzStateP.c4];lia);exact c8|
      replace a with (p+76) by (change (Z.of_nat (cells_size middle)) with 60;cbn [cells_size csize GzStateP.c4 GzStateP.c8];lia);exact c76|
      replace a with (p+88) by (change (Z.of_nat (cells_size middle)) with 60;change (Z.of_nat (cells_size start)) with 8;cbn [cells_size csize GzStateP.c4 GzStateP.c8];lia);exact c88|
      let sz:=eval cbv [cells_size csize GzStateP.c4 GzStateP.c8 middle last start cs gz_cells firstn skipn Nat.add] in (cells_size z) in
      apply (keep a (Z.of_nat sz) z);first [reflexivity|eassumption|
        cbn [cells_size csize GzStateP.c4 GzStateP.c8 middle last start cs gz_cells firstn skipn Nat.add];lia]] end.
Qed.
