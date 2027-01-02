(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzGetsM GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferNativeCopyAU GzipGetsCopyInputsAU GzipGetsLineCopyAU GzipGetsBufferedSearchAU.
Import ListNotations. Local Open Scope Z_scope.
Module Line := GzipBufferedGets.
Module Walk := GzipGetsLineCopyAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsLineCopyA.
Module Index := GzipGetsLineCopyA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc n := (wz (AddrAUS.f_gzgets+n)).
Local Notation io := AddrAUS.d_sc_io.
Local Notation count bs := (Z.of_nat (length bs)).

Definition entry_at dst top p cursor cap left mark s6 s7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :=
  MS (mkR link (wz (top-144)) gp tp t0 t1 t2 (wz left) (wz (shadow_of (p+16))) (wz mark) a1 a2 a3 a4 a5 a6 a7
    (wz p) (wz (p+8)) (wz (p+16)) (wz dst) s6 s7 (wz cursor) (wz (shadow_of p)) (wz cap) (wz (shadow_of (p+8)))
    t3 t4 t5 t6) fr (pc 476) fc None m (seg_rom psegsAUS).
Definition entry := entry_at io.

Theorem transfer_at {rc:runConstT} R dst top p cursor lo len g s6 s7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 fr fc m junk :
  let left:=len-1 in let cap:=Z.min (gz_have g) left in let input:=Line.chunk g left in
  let index:=GzGetsM.eol_index input 0 in let mark:=Index.found_at cursor index in
  let bytes:=Line.line input in let k:=count bytes in
  io<=dst -> dst+left<=io+32768 -> 1<len<=32768 -> 0<gz_have g<2^31 -> -2^63<=gz_pos g -> gz_pos g+k<2^63 -> GzReadM.gz_rhinv g ->
  AddrAUS.img_hi<=p -> p+248<=lo -> HIGHMEM_LO<=lo -> lo<=top-4240 -> top<=2^47 ->
  AddrAUS.img_hi<=cursor -> cursor+cap<=lo ->
  gz_blkA m p -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  rw_cells psegsAUS m p [C4 (wz (gz_have g))] -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAUS m (p+16) [C8 (wz (gz_pos g))] ->
  GzipGetsCopyInputsAU.copy_pre_at R dst cursor (length bytes) (GzStateP.zbytes bytes) junk m (top-144) ->
  evtF psegsAUS R (fun ms=>exists v0 v1 v2 z1 z2 z3 z4 z5 z6 z7 u3 u4 u5 u6 mf,
    ms=Walk.fields (pc (Walk.next_offset mark left k)) p top (pc 516) gp tp v0 v1 v2 (wz (dst+k)) z1 z2 z3 z4 z5 z6 z7
      (if mark=?0 then dst+k else dst) mark k cursor (Walk.remaining mark left k) u3 u4 u5 u6 fr fc mf /\
    rw_cells psegsAUS mf dst [CB (length bytes) (GzStateP.zbytes bytes)] /\
    rw_cells psegsAUS mf p [C4 (wz (gz_have g-k))] /\ rw_cells psegsAUS mf (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAUS mf (p+16) [C8 (wz (gz_pos g+k))] /\
    munch [(dst,dst+k);(top-4240,top-144);(p,p+4);(p+8,p+24)] m mf /\
    wmono psegsAUS m mf /\ mem_inv psegsAUS mf /\ stk psegsAUS mf lo (top-144))
    (entry_at dst top p cursor cap left mark s6 s7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros left cap input index mark bytes k start_bound end_bound len_ok have poslo poshi rh pbase ptop safe room ceiling srcbase srctop block area
    RIMG MI ST HV NX POS (src & length_ok & writable_dst & sz & dz & sw & dw & rt & stkz & mapped & rsp & rs & rd & ws & wd).
  destruct (Line.copy_window g left rh ltac:(lia) ltac:(unfold left;lia)) as (range & _ & search).
  fold input bytes cap k index in range,search.
  assert (select:Index.count cap index=k) by
    (unfold Index.count;destruct index as [i|];[lia|unfold cap in *;lia]).
  assert (valid:forall i,index=Some i -> 0<=i<cap).
  { intros i hit. rewrite hit in search;lia. }
  assert (remaining:mark=0 -> 0<=left-k<2^31) by (unfold cap,left in *;lia).
  assert (picture:0<io /\ io+32769<=AddrAUS.img_hi /\ AddrAUS.img_hi<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  assert (mark_range:0<=mark<2^64) by (unfold mark,Index.found_at;destruct index as [i|];[specialize (valid i eq_refl)|];lia).
  unfold entry_at. eapply evtF_cut.
  - pose proof (Walk.select R m link (wz (top-144)) gp tp t0 t1 t2 (wz left) (wz (shadow_of (p+16)))
      (wz p) (wz (p+8)) (wz (p+16)) (wz dst) s6 s7 (wz (shadow_of p)) (wz (shadow_of (p+8))) a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc cursor cap index ltac:(lia) ltac:(lia) ltac:(unfold cap,left;lia) valid RIMG) as walk.
    cbv zeta in walk;rewrite select in walk;exact walk.
  - intros at_copy ->. eapply evtF_cut.
    + eapply BufferNativeCopyAU.copy with (lo:=lo)(SP:=top-144)(src:=cursor)(dst:=dst)(n:=length bytes)
        (bs:=GzStateP.zbytes bytes)(junk:=junk);first [reflexivity|eassumption|fold k;unfold left in *;lia].
    + intros after (v0 & v1 & v2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & u3 & u4 & u5 & u6 & mid &
        -> & wrote & wm & inv & data & _ & stack). fold k in wrote,data.
      replace (ret_pc (pc 516)) with (pc 516) by (apply bv_eq;vm_compute;reflexivity).
      assert (changed:munch [(dst,dst+k);(top-4240,top-144)] m mid) by
        (replace (top-4240) with (top-144-4096) by lia;exact wrote).
      assert (cells:forall a cs,p<=a -> a+Z.of_nat (cells_size cs)<=p+248 -> rw_cells psegsAUS m a cs -> rw_cells psegsAUS mid a cs).
      { intros a cs low high original. eapply rw_cells_transport;[exact original|exact changed|exact wm|].
        cbn [disjoint_from];unfold left in *;intuition lia. }
      assert (owned:gz_blkA mid p).
      { destruct block as (al & shadow & app). eapply gz_blkA_munch;[unfold amem_rng,HIGHMEM_LO in *;lia| |exact (conj al (conj shadow app))|exact changed].
        intros x band;cbn [outside];unfold amem_rng,SHB,HIGHMEM_LO,left,cap in *;intuition lia. }
      eapply evtF_mono.
      * eapply (Walk.advance R mid (pc 516) gp tp v0 v1 v2 (wz dst) z1 z2 z3 z4 z5 z6 z7 u3 u4 u5 u6 fr fc
          p top lo dst mark k cursor left (gz_have g) (gz_pos g));first [eassumption|lia|eapply cells;[lia|cbn;lia|eassumption]].
      * intros resumed (q1 & q2 & mf & arrived & count_cell & next & advanced & fields & writable & mem_ok & child).
        exists v0,v1,v2,q1,q2,z3,z4,z5,z6,z7,u3,u4,u5,u6,mf. split;[exact arrived|]. split.
        -- eapply rw_cells_transport;[exact data|exact fields|exact writable|].
           cbn [cells_size csize];rewrite Nat.add_0_r;fold k;cbn [disjoint_from];unfold left in *;intuition lia.
        -- do 3 (split;[assumption|]). split.
           ++ eapply munch_trans;eapply munch_weaken;[|exact changed| |exact fields];intros a outside_all;cbn [outside] in *;tauto.
           ++ exact (conj (wmono_trans _ _ _ _ wm writable) (conj mem_ok child)).
Qed.

Theorem transfer {rc:runConstT} R top p cursor lo len g s6 s7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 fr fc m junk :
  let left:=len-1 in let cap:=Z.min (gz_have g) left in let input:=Line.chunk g left in
  let index:=GzGetsM.eol_index input 0 in let mark:=Index.found_at cursor index in
  let bytes:=Line.line input in let k:=count bytes in
  1<len<=32768 -> 0<gz_have g<2^31 -> -2^63<=gz_pos g -> gz_pos g+k<2^63 -> GzReadM.gz_rhinv g -> (left<=gz_have g \/ In 10 input) ->
  AddrAUS.img_hi<=p -> p+248<=lo -> HIGHMEM_LO<=lo -> lo<=top-4240 -> top<=2^47 ->
  AddrAUS.img_hi<=cursor -> cursor+cap<=lo ->
  gz_blkA m p -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo (top-144) ->
  rw_cells psegsAUS m p [C4 (wz (gz_have g))] -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAUS m (p+16) [C8 (wz (gz_pos g))] ->
  GzipGetsCopyInputsAU.copy_pre_at R io cursor (length bytes) (GzStateP.zbytes bytes) junk m (top-144) ->
  evtF psegsAUS R (fun ms=>exists v0 v1 v2 z1 z2 z3 z4 z5 z6 z7 u3 u4 u5 u6 mf,
    ms=Walk.fields (pc 732) p top (pc 516) gp tp v0 v1 v2 (wz (io+k)) z1 z2 z3 z4 z5 z6 z7
      (if mark=?0 then io+k else io) mark k cursor (if mark=?0 then 0 else left) u3 u4 u5 u6 fr fc mf /\
    rw_cells psegsAUS mf io [CB (length bytes) (GzStateP.zbytes bytes)] /\
    rw_cells psegsAUS mf p [C4 (wz (gz_have g-k))] /\ rw_cells psegsAUS mf (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAUS mf (p+16) [C8 (wz (gz_pos g+k))] /\
    munch [(io,io+k);(top-4240,top-144);(p,p+4);(p+8,p+24)] m mf /\
    wmono psegsAUS m mf /\ mem_inv psegsAUS mf /\ stk psegsAUS mf lo (top-144))
    (entry top p cursor cap left mark s6 s7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros left cap input index mark bytes k width have low high rh stop. cbv zeta.
  pose proof (Line.copy_shape g left rh (proj1 have) ltac:(unfold left;lia) stop) as (size & _ & found).
  fold input bytes k index in size,found.
  intros pbase ptop safe room ceiling srcbase srctop block area rom valid stack hv nx pos ready.
  assert (exit:Walk.next_offset mark left k=732 /\ Walk.remaining mark left k=(if mark=?0 then 0 else left)).
  { unfold mark,Index.found_at,Walk.next_offset,Walk.remaining.
    destruct index as [j|].
    - assert (above:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
      rewrite (proj2 (Z.eqb_neq (cursor+j) 0) ltac:(lia));auto.
    - rewrite <-found,Z.sub_diag;reflexivity || auto. }
  pose proof (transfer_at R io top p cursor lo len g s6 s7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m junk ltac:(lia) ltac:(unfold left;lia) width have low high rh pbase ptop safe room ceiling
    srcbase srctop block area rom valid stack hv nx pos ready) as run.
  fold left cap input index mark bytes k in run |- *. destruct exit as [target left']. now rewrite target,left' in run.
Qed.
