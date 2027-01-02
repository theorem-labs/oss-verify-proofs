(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require PushCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushReturnAU DriverAstrSerializationFrameAU.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA InflatePushInputReadyA InflatePushStreamReadyA
  InflatePushHeaderReadyA InflatePushOutputReadyA InflatePushHookReadyA DriverAstrInflatePushReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfLeafA ArmFrameKitSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressImageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation opened := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo LR HP AI).
#[local] Abbreviation public_post := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.infw_postA AI).

Section Call.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint) (d0 dx d:DS)
    (s:PStateA) (m:mem) (c:vmc) (la lbl:list (aptrA*Z*Z)) (ha:Z->option Z) (err:word)
    (slot:N) (hn:Z) (z:zstrm) (ist:inflate_state) (pv inp outp:Z) (hw:word) (input:list Z) (cap fl:N).
Let G:=arm_ctxA F FB.
Let sp:=wz (ac_s1 F).
Let tp:=wz RATP_A.
Let hd:=DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist).
Let flush:=ZArmsGen.inf_flushes fl.
Variables (ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32).

Definition post (r:(inflate_state*ZRet*gz_header)*DS) s' R' ms' :=
  let '(((st',zr),hd'),d'):=r in
  let final:=InflatePushResult.file d' slot hn (zr_strm zr) st' (is_head ist) hd' in
  (exists hp, public_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (ac_L G) R d s (ac_lb G++la) lbl (ac_fk G) ha (ac_lo G) pv inp outp (Z.of_N cap) hp input ist hd m r s' R' ms') /\
  presFA AI G (winVA G) m (ms_mem ms') /\ dinv final /\ exists nl, opened G R' final s' (ms_mem ms') c la (nl++lbl) err /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha (ms_mem ms') final (pws c) la (nl++lbl).

Theorem call :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.ctx23 resv F FB sv -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.room23 d0 21 dx -> d_alloc_n d=d_alloc_n dx ->
  dinv d -> fpA F R -> opened G R d s m c la lbl err -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.src23 d c slot hn z ist pv hw ->
  0<inp<2^64 -> 0<outp<2^64 ->
  rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz inp)] -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  Forall (fun b=>0<=b<256) input -> zlength input<=8192 -> Z.of_N cap<=16384 -> Z_NO_FLUSH<=flush<=Z_TREES ->
  bytes_at psegsAUS m inp (Stdio.to_bytes input) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA m pv inp (zlength input) outp (Z.of_N cap) ->
  bv_unsigned ra mod 2=0 -> frm0 fc ->
  implMDA R (InflatePushModel.public_call resv z ist input cap fl hd d) s post
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) fr (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.A_INFLATE) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx budget count driver fp state library selected ip op in_cell out_cell values size capacity flag contents cursors even rounding.
  pose proof state as with_string.
  apply DriverAstrSerializationFrameAU.opened in state as [state _].
  destruct selected as (_ & _ & small & _ & handle & pointer).
  pose proof pointer as word. rewrite nthN_nth in word.
  assert (obj:h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist)) by now rewrite handle.
  pose proof state as (_ & _ & _ & _ & scratch & heap & _).
  pose proof ctx as (context & top & block & _).
  pose proof context as (_ & floor & distance & upper & range & _).
  assert (lo:ATOP<=ac_lo G) by (change (ATOP<=ac_lo F);lia).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHeaderReadyA.from_driver G R (psa_m s) m la lbl heap d (pws c) ha slot z ist pv inp
    (zlength input) (ac_lo G) sp library small obj word scratch in_cell ltac:(lia) size lo) as (hp & hdr).
  destruct hdr as (head & header & fit & ranges & separate & header_apart).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushInputReadyA.from_opened G R d s m c la lbl err inp (zlength input) state ip in_cell
    ltac:(unfold zlength in *;lia)) as (pad & input_above & input_top & _ & input_client & input_inside & input_slice).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushStreamReadyA.from_driver G R d s m c la lbl ha slot z ist hn pv inp (zlength input)
    (ac_lo G) sp heap library lo small handle pointer scratch in_cell ltac:(lia) size)
    as (represented & aligned & stream_inside & apart_stack & footprint & carrier & input_apart).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushOutputReadyA.from_opened G R d s m c la lbl err d ha slot z ist pv inp (zlength input)
      outp (Z.of_N cap) (ac_lo G) sp hp state library small obj word ip op in_cell out_cell size ltac:(lia) lo head)
    as (junk & output & olen & positive & above & stack & output_range & output_client & output_slice & output_apart & empty).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushHookReadyA.from_opened resv F FB R d0 dx d s m c la lbl err sv ra fc
     ctx budget count driver fp state even rounding)
    as (hook & sp_bound & trace & singleton & uar & shbase & free & fake & fake_bounds &
      (lenfix & distfix & order & checksum) & lbase & lext & dbase & dext).
  assert (inside_stack:ac_lo G<=bv_unsigned sp<=ac_sp G).
  { unfold sp. rewrite unsigned_lit;change (ac_lo F<=ac_s1 F<=ac_sp F) || idtac.
    all: pose proof (@ATOP_lo rc);unfold ATOP_MIN,ARM_STACK_A,SAU_DS_FRAME in *;lia. }
  assert (spare:d_alloc_n d+1<2^31).
  { destruct budget as (room & _ & effect & _). pose proof room as ((_ & limit & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ effect).
    unfold ARM_TICKS_MAX in limit;lia. }
  pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB context block)) as site.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.InfLeafA.implMDA_leaves.
    eapply (PushCombined.lower resv (ac_L G) R d s (ac_lb G++la) lbl (ac_fk G) ha m
      ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      fr fc (ac_lo G) pv flush inp outp (Z.of_N cap) hp input z ist hd junk);
      first [eassumption | change (zlength input+4<2^31);lia | left;change (inp+zlength input<=ac_lo G);lia].
  - intros [[[st' zr] hd'] d'] s' R' ms' [native leaf].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushReturnAU.returned resv G ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      R d s la lbl ha c slot z pv inp outp cap fl hp input ist m err st' zr hd' d' s' R' ms'
      native leaf site inside_stack with_string library driver spare small obj word out_cell ltac:(lia) capacity head values size)
      as (kept & _ & valid & nl & open_return & library_return).
    unfold post;split;[now exists hp|]. split;[exact kept|]. rewrite handle in valid,open_return,library_return.
    exact (conj valid (ex_intro _ nl (conj open_return library_return))).
Qed.
End Call.
