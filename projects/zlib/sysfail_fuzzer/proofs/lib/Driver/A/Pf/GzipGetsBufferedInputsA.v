(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells FP Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzRepsCA GzWriteSA GzReadSA GzCallInstSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA ShadowKitA A_zallocA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require BufferSourceA GzipReadFileStartFrameA GzipReadTransferA GzipReadInputsA
  GzipReadStaticA GzipReadBufferLoopFrameA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Op := stage_siteSA_io_proof.
Module Native := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation zero := (Z_to_bv 8 0).
Local Notation io := AddrAS.d_sc_io.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation buffer := (GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).
Local Notation count bs := (Z.of_nat (length bs)).

Local Lemma byte_at m old k : 0<=k<32768 -> rw_cells psegsAS m io [CB 32769 old] ->
  exists b,rw_cells psegsAS m (io+k) [C1 b].
Proof.
  intros within cell. set (i:=Z.to_nat k). set (rest:=(32768-i)%nat).
  assert (bounded:(i<=32768)%nat) by (change (Z.to_nat k<=Z.to_nat 32768)%nat;apply Z2Nat.inj_le;lia).
  assert (total:(i+1+rest)%nat=32769%nat) by (change 32769%nat with (S 32768%nat);unfold rest;lia).
  replace 32769%nat with (i+(1+rest))%nat in cell by lia.
  pose proof (Op.rw_cells_CB_suffixA m io i (1+rest) old cell) as tail.
  replace (Z.of_nat i) with k in tail by (unfold i;lia).
  pose proof (Op.rw_cells_CB_prefixA m (io+k) 1 rest (skipn i old) tail) as one.
  destruct (skipn i old) as [|b more];[destruct one as [([bad _] & _) _];discriminate|].
  exists b. destruct one as ((_ & bytes) & wr);split;[split;[cbn;auto|exact bytes]|exact wr].
Qed.

 
Lemma terminator_at {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B old offset :
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  0<=offset<32768 -> rw_cells psegsAS m io [CB 32769 old] ->
  exists b,rw_cells psegsAS m (io+offset) [C1 b] /\ rng R (io+offset) 1 /\
    u8ro psegsAS m (shadow_of (io+offset)) [zero] /\ rng R (shadow_of (io+offset)) 1.
Proof.
  intros [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & globals & _ & _ & (_ & _ & _ & shad) & _) _]
    image range full.
  destruct (byte_at m old offset range full) as (b & byte).
  assert (region:AddrAS.img_lo<=io /\ io+32769<=AddrAS.img_hi) by (split;apply Z.leb_le;reflexivity).
  pose proof (BufferSourceA.image_geometry false R m 32769 ltac:(change (0<32769<=32769);lia) image shad globals)
    as ((r & _ & global) & _).
  change (bytes_at psegsAS m (shadow_of io) (repeat zero 4096++[Z_to_bv 8 r])) in global.
  pose proof (proj1 (proj1 (bytes_at_app _ _ _ _ _) global)) as zeroes. change (shz0 psegsAS m io 32768) in zeroes.
  pose proof (ShadowKitA.shz0_sub psegsAS m io 32768 (io+offset) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) zeroes) as shadow.
  unfold shz0,nshz in shadow;replace (io+offset+1-1) with (io+offset) in shadow by lia;rewrite Z.sub_diag in shadow.
  exists b. split;[exact byte|]. split;[eapply rng_sub';[exact image|intros;lia]|]. split;[exact shadow|].
  eapply rng_sub';[exact shad|]. unfold shadow_of,SHB;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8.
  intros;Z.div_mod_to_equations;lia.
Qed.

Lemma prepare_at {rc:runConstT} resv D T L R m st d lb lib fk ra sp tp fc lo B p g len cursor offset old :
  let top:=bv_unsigned sp in let left:=len-1 in let cap:=Z.min (gz_have g) left in
  let input:=GzipBufferedGets.chunk g left in let bytes:=GzipBufferedGets.line input in let k:=count bytes in
  4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gz_mode g=GZ_READ -> gz_skip g=0 -> 0<gz_have g -> 1<len<=32768 -> 0<=offset -> offset+len<=32768 ->
  0<=cursor<2^64 -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] -> rw_cells psegsAS m io [CB 32769 old] ->
  exists junk b, GzipReadTransferA.copy_pre_at R (io+offset) cursor (length bytes) (GzStateP.zbytes bytes) junk m (top-176) /\
    0<k<len /\ gz_have g<2^31 /\ gz_blkA m p /\ gz_fpA R p /\
    AddrAS.img_hi<=p /\ p+248<=lo /\ HIGHMEM_LO<=lo /\ lo<=top-4272 /\ top<=2^47 /\
    Native.nrl_geoA 176 top lo /\ Native.nrl_fpA R 176 top /\ mem_inv psegsAS m /\ stk psegsAS m lo (top-176) /\
    rw_cells psegsAS m p [C4 (wz (gz_have g))] /\ rw_cells psegsAS m (p+16) [C8 (wz (gz_pos g))] /\
    rw_cells psegsAS m (io+offset+k) [C1 b] /\ rng R (io+offset+k) 1 /\
    u8ro psegsAS m (shadow_of (io+offset+k)) [zero] /\ rng R (shadow_of (io+offset+k)) 1 /\ buffer p g (io+offset) len m (lm d lib) tp.
Proof.
  intros top left cap input bytes k depth entry hand mode skip have limit start_bound total_bound cursor_range ptr whole.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  destruct (GzipBufferedGets.copy_window g left rh have ltac:(unfold left;lia)) as (take & same & _).
  fold input bytes k cap in take,same.
  assert (length_ok:0<k<len) by (unfold cap,left in *;lia).
  set (off:=Z.to_nat offset). set (rest:=(32769-off)%nat).
  assert (offz:Z.of_nat off=offset) by (unfold off;lia).
  assert (total:(off+rest)%nat=32769%nat) by (unfold rest;rewrite Nat.add_comm;apply Nat.sub_add;apply Nat2Z.inj_le;rewrite offz;change (offset<=32769);lia).
  assert (avail:rw_cells psegsAS m (io+offset) [CB rest (skipn off old)]).
  { rewrite <-offz. apply Op.rw_cells_CB_suffixA. now rewrite total. }
  assert (rest_size:offset+Z.of_nat rest=32769).
  { rewrite <-offz,<-Nat2Z.inj_add,total. reflexivity. }
  assert (fits:(length bytes<=rest)%nat) by (apply Nat2Z.inj_le;fold k;lia).
  pose proof (GzipReadStaticA.arguments_at resv D T L R m st d lb lib fk ra sp tp fc lo B p g offset
    (length bytes) rest (skipn off old) entry hand avail start_bound ltac:(fold k;lia) ltac:(fold k;lia) fits)
    as (destination & apart & rd & dw & wd).
  pose proof (GzipReadBufferLoopFrameA.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth entry hand)
    as (above & below & floor & space & _). fold top in space.
  pose proof (@RunDraw.atop_range rc) as atop.
  assert (image:0<io /\ io+32769<=AddrAS.img_hi /\ AddrAS.img_hi<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  destruct (GzipReadInputsA.prepare resv D T L R m st d lb lib fk ra sp tp fc lo B (wz p) p g (io+offset) (length bytes)
    depth entry ltac:(apply wa_unsigned;lia) hand mode skip ltac:(fold k;unfold cap in *;lia) destination apart rd dw wd)
    as (source & junk & ready & copy & separation & _ & count_cell & addr & pos & _ & _ & size).
  destruct ready as (_ & _ & _ & block & valid & stack & (low & aligned & ceiling & upper & imglo) & (RIMG & stack272) & _ & _ & area).
  fold top in low,aligned,ceiling,upper,stack272,stack.
  pose proof (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ addr ptr) as equal.
  pose proof separation as (_ & nonnegative & bound & _). fold k in bound.
  assert (source=cursor) by
    (apply (f_equal bv_unsigned) in equal;rewrite !wa_unsigned in equal by lia;exact equal).
  subst source. rewrite same in copy. destruct copy as (src & src_len & dst & sz & dz & sw & dst_win & rt & _ & _ & _ & rs & dst_fp & ws & dst_sfp).
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & _ & _ & globals & stack_shadow & _ &
    (stack_fp & _ & _ & shad) & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & stack_limit & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & stack_room).
  assert (ge:HIGHMEM_LO<=lo) by (unfold HIGHMEM_LO;lia).
  destruct (terminator_at resv D T L R m st d lb lib fk ra sp tp fc lo B old (offset+k) entry RIMG ltac:(lia) whole)
    as (b & terminator & term_window & shadow & shadow_window).
  replace (io+(offset+k)) with (io+offset+k) in terminator,term_window,shadow,shadow_window by ring.
  pose proof (GzipReadStaticA.arguments_at resv D T L R m st d lb lib fk ra sp tp fc lo B p g offset
    (Z.to_nat len) rest (skipn off old)) as all. cbv zeta in all;rewrite Z2Nat.id in all by lia.
  destruct (all entry hand avail start_bound ltac:(lia) ltac:(lia) ltac:(apply Nat2Z.inj_le;rewrite Z2Nat.id by lia;lia)) as (buffered & _).
  exists junk,b. split.
  - unfold GzipReadTransferA.copy_pre_at. do 8 (split;[assumption|]).
    split;[unfold stk_shz0 in *;eapply ShadowKitA.shz0_sub;[| | | | |exact stack_shadow];unfold HIGHMEM_LO,top in *;lia|].
    split;[eapply A_zallocA.stk_mapped;[exact stack|exact imglo|lia|lia]|].
    split;[eapply rng_sub;[exact stack_fp|unfold top in *;lia|unfold top in *;lia]|].
    exact (conj rs (conj dst_fp (conj ws dst_sfp))).
  - split;[exact length_ok|]. split;[exact size|]. split;[exact block|]. split;[exact area|].
    split;[exact above|]. split;[lia|]. split;[exact ge|]. split;[lia|]. split;[exact ceiling|].
    split;[unfold Native.nrl_geoA;intuition lia|]. split;[split;[exact RIMG|eapply rng_sub;[exact stack272|lia|lia]]|].
    split;[exact valid|]. split;[apply (proj1 (stk_split _ _ lo (top-176) top stack ltac:(lia)))|].
    split;[exact count_cell|]. split;[exact pos|]. split;[exact terminator|].
    exact (conj term_window (conj shadow (conj shadow_window buffered))).
Qed.
