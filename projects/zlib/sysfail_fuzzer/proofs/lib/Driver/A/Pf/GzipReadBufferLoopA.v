(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Cells Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadBufferedA
  GzipReadTransferA GzipReadPrefixUpdateA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Transfer := GzipReadTransferA.
Module Update := GzipReadPrefixUpdateA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation link := (wz (AddrAS.f_gz_read+936)).

Theorem copy {rc:runConstT} R p sp lo dest cursor pos err got n have count bytes junk
    ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56
    r2 r4 r9 lr gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m :
  let k:=Z.of_nat count in
  let saved:=F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  k=Z.min have n -> 0<have<2^31 -> 0<n<2^31 -> -2^31<=err<2^31 ->
  F.grd_st_preA p m R sp lo saved -> Transfer.copy_pre R sp dest cursor count bytes junk m ->
  Transfer.separation p sp dest cursor count ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m (p+16) [C8 (wz pos)] -> rw_cells psegsAS m (p+120) [C4 (wz err)] ->
  evtF psegsAS R (fun ms=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 final,
    rw_cells psegsAS final dest [CB count bytes] /\ rw_cells psegsAS final p [C4 (wz (have-k))] /\
    rw_cells psegsAS final (p+8) [C8 (wz (cursor+k))] /\ rw_cells psegsAS final (p+16) [C8 (wz (pos+k))] /\
    munch [(dest,dest+k);(sp-272-4096,sp-272);(p,p+4);(p+8,p+24)] m final /\ wmono psegsAS m final /\
    if n<=?have then
      ms=MS (mkR ra (wz sp) gp tp i0 i1 i2 s0 s1 (wz (got+k)) y1 y2 y3 y4 y5 y6 y7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
      mem_inv psegsAS final /\ stk psegsAS final lo sp
    else exists r9',ms=F.grd_ms2A (Update.target err) p (wz n) (wz (dest+k)) (wz k) (wz (n-k)) (wz (got+k)) r9'
      link gp tp i0 i1 i2 (wz (Update.status err)) y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc final sp /\
      F.grd_st_preA p final R sp lo saved)
    (F.grd_ms2A (AddrAS.f_gz_read+848) p r2 (wz dest) r4 (wz n) (wz got) r9 lr gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m sp).
Proof.
  intros k saved amount available width signed ready pre apart count_cell ptr pos_cell error_cell.
  eapply evtF_cut;[eapply GzipReadBufferedA.copy_count;[exact ready|exact count_cell|exact ptr|lia|lia]|].
  intros ms ->. rewrite <-amount. destruct (Z.leb_spec n have) as [full|short].
  - rewrite Z.min_r in amount by lia. subst n. eapply evtF_mono.
    + eapply Transfer.copy_and_return with (bs:=bytes)(junk:=junk)(err:=err)(pos:=pos)(have:=have)(lo:=lo);
        first [eassumption|lia].
    + intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & final & -> &
        copied & left & next & advanced & writes & wm & valid & stack).
      exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,final.
      exact (conj copied (conj left (conj next (conj advanced (conj writes (conj wm (conj eq_refl (conj valid stack)))))))).
  - rewrite Z.min_l in amount by lia. subst have. eapply evtF_cut.
    + eapply Transfer.copy_to_update with (bs:=bytes)(junk:=junk)(lo:=lo);first [eassumption|lia].
    + intros ms (i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & mid & -> &
        prepared & data & changed & wm1 & fields).
      eapply evtF_mono.
      * eapply Update.run with (err:=err)(pos:=pos)(cursor:=cursor)(lo:=lo);
          first [eassumption|lia|eapply fields;[lia|cbn;lia|eassumption]].
      * intros ms (r9' & y1 & y2 & final & -> & frame & empty & next & advanced & stores & wm2).
        exists i0,i1,i2,y1,y2,x3,x4,x5,x6,x7,i3,i4,i5,i6,final.
        split.
        -- eapply rw_cells_transport;[exact data|exact stores|exact wm2|].
           pose proof apart as (_ & _ & _ & _ & disjoint & _). cbn [cells_size csize];rewrite Nat.add_0_r.
           clear -disjoint. cbn [disjoint_from];intuition lia.
        -- rewrite Z.sub_diag. do 3 (split;[assumption|]). split.
           ++ eapply munch_trans;eapply munch_weaken;[|exact changed| |exact stores];
                intros x outside_all;cbn [outside] in *;tauto.
           ++ split;[exact (wmono_trans _ _ _ _ wm1 wm2)|]. exists r9';now split.
Qed.
