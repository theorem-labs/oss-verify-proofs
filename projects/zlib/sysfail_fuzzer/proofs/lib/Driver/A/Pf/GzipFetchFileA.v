(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzipReadFrameA GzipReadFileLoopA GzipReadFileEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileErrnoA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

Definition load_state pc p out capacity ra sp gp tp t0 t1 t2 errno a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m :=
  MS (mkR ra sp gp tp t0 t1 t2 (wz p) (wz (shadow_of p+9)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz errno) (wz (shadow_of p+3)) (wz (p+28)) (wz (shadow_of errno))
    (wz (p+76)) (wz out) (wz capacity) (wz 7) (wz (shadow_of p)) (wz (shadow_of p+9))
    t3 t4 t5 t6) fr (wz pc) fc None m (seg_rom psegsAS).

Lemma read_call p out capacity got fd link sp gp tp t0 t1 t2 errno a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  -2^31<=fd<2^31 -> 0<=got<capacity -> capacity<2^31 ->
  rw_cells psegsAS m p [C4 (wz got)] -> rw_cells psegsAS m (p+28) [C4 (wz fd)] ->
  evtF psegsAS R (fun ms=>ms=load_state AddrAS.f_tramp_sys_read p out capacity (wz (AddrAS.f_gz_fetch+808))
      sp gp tp t0 t1 t2 errno (wz fd) (wz (out+got)) (wz (Z.min (capacity-got) (2^30)))
      a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)
    (load_state (AddrAS.f_gz_fetch+760) p out capacity link sp gp tp t0 t1 t2 errno
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG descriptor count bound have field.
  unfold load_state. gr_sv p AL SZ RV FPS. shz_rd0 SZ SV. shz_rd SZ 3.
  do 2 zstep. if_false. zstep. rewrite zx32_smallL by lia.
  zstep. rewrite (swrap32_smallL (capacity-got)) by lia.
  do 2 zstep. destruct (Z_lt_le_dec (capacity-got) (2^30)) as [below|capped];
    [brF_t branch|brF_f branch;zstep].
  all: clear branch;do 2 zstep;if_false;zstep;rewrite (sx32_small fd) by lia;do 2 zstep.
  all: unfold id in ESV;subst SV;apply evtF_done;unfold load_state,shadow_of.
  - rewrite Z.min_l by lia. reflexivity.
  - rewrite Z.min_r by lia. reflexivity.
Qed.

 
Lemma positive p out capacity got r link sp gp tp t0 t1 t2 errno a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R :
  gz_blkA m p -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) -> mem_inv psegsAS m ->
  rw_cells psegsAS m p [C4 (wz got)] -> 0<=got<capacity -> 0<r<=capacity-got -> capacity<2^31 ->
  evtF psegsAS R (fun ms=>exists mf,
     ms=load_state (AddrAS.f_gz_fetch+(if got+r <? capacity then 760 else 1004))
       p out capacity link sp gp tp t0 t1 t2 errno (wz (got+r)) (wz got) a2 a3 a4 a5 a6 a7
       t3 t4 t5 t6 fr fc mf /\
     rw_cells psegsAS mf p [C4 (wz (got+r))] /\ munch [(p,p+4)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf)
    (load_state (AddrAS.f_gz_fetch+808) p out capacity link sp gp tp t0 t1 t2 errno
      (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros (AL & SZ & RV) (FPB & FPS) RIMG MI have count result bound.
  pose proof (munch_refl [(p,p+4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (apart:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold load_state. gr_sv p AL SZ RV FPS. shz_rd0 SZ SV.
  zstep. rewrite Z.add_0_r,swrap32_smallL by lia. zstep. decide_lts false.
  do 2 zstep. if_false. zstep. rewrite (sx32_small got) by lia.
  zstep. rewrite (swrap32_smallL (got+r)) by lia. do 2 zstep.
  destruct (Z.ltb_spec (got+r) capacity) as [more|full]; [brF_t branch|brF_f branch;zstep].
  all: clear branch;unfold id in ESV;subst SV;apply evtF_done;unfold load_state,shadow_of;
    eexists;split;[reflexivity|];exact (conj have (conj MU (conj WM MI))).
Qed.

 
Lemma eof p out capacity link top lo gp tp t0 t1 t2 errno a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R old :
  let sp:=top + -208 in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> (p+248<=sp \/ top<=p) ->
  rw_cells psegsAS m (sp+88) [C8 (wz (shadow_of p+11))] -> rw_cells psegsAS m (sp+96) [C8 (wz (p+88))] ->
  rw_cells psegsAS m (p+88) [C4 old] ->
  evtF psegsAS R (fun ms=>exists mf,
     ms=load_state (AddrAS.f_gz_fetch+1008) p out 0 link (wz sp) gp tp t0 t1 t2 errno
       (wz 1) (wz (p+88)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf /\
     rw_cells psegsAS mf (p+88) [C4 (wz 1)] /\ munch [(p+88,p+92)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf)
    (load_state (AddrAS.f_gz_fetch+808) p out capacity link (wz sp) gp tp t0 t1 t2 errno
      (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp (AL & SZ & RV) (FPB & FPS) (low & aligned & high & floor & img) (RIMG & RSTK)
    MI separate shadow_slot eof_slot field.
  pose proof (munch_refl [(p+88,p+92)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (apart:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp in *. unfold HIGHMEM_LO in floor. unfold load_state,shadow_of in *.
  replace (top + -208+88) with (top + -120) in shadow_slot by ring.
  replace (top + -208+96) with (top + -112) in eof_slot by ring.
  gr_sv p AL SZ RV FPS. shz_rd SZ 11.
  do 2 zstep. if_true. zstep. if_false. do 3 zstep. if_false. do 5 zstep.
  unfold id in ESV;subst SV;apply evtF_done;unfold load_state,shadow_of.
  eexists;split;[reflexivity|]. exact (conj field (conj MU (conj WM MI))).
Qed.

 
Lemma negative_code p out capacity r err link top lo gp tp t0 t1 t2 E a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R :
  let sp:=top + -208 in
  gz_blkA m p -> GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> -2^31<=r<0 -> -2^31<=err<2^31 ->
  grd_errnoA p E m R (top+64) -> rw_cells psegsAS m E [C4 (wz err)] ->
  evtF psegsAS R (fun ms=>ms=load_state (AddrAS.f_gz_fetch+968) p out capacity link (wz sp) gp tp t0 t1 t2 E
    (wz err) (wz 11) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)
    (load_state (AddrAS.f_gz_fetch+808) p out capacity link (wz sp) gp tp t0 t1 t2 E
    (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp (AL & SZ & RV) (low & aligned & high & floor & img) (RIMG & RSTK) MI result er
    (SE & E4 & RE & EFR & EBL & FPE & FPSE) errno.
  ge_facts p E (top+64) SE E4 RE FPSE. ge_rd E SE RDE.
  unfold sp,HIGHMEM_LO,load_state in *. unfold shadow_of.
  zstep. rewrite Z.add_0_r. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. change (r mod 2^64) with (bv_wrap 64 r).
  rewrite F_tramp_sysm_get.swrap_wrap_int by lia. zstep. decide_lts true. zstep. decide_lts true.
  zstep. destruct RO as [zero|(covered & nonzero)].
  1: rewrite zero;zstep;if_false.
  2: rewrite (sxb_smallL r0) by lia;zstep;brF_t branch.
  2: do 2 zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;reflexivity).
  2: assert (covered_word:E mod 8+3<r0) by (Z.div_mod_to_equations;lia).
  2: assert (offset:0<=E mod 8<8) by (apply Z.mod_pos_bound;lia).
  2: zstep;lts_t.
  all: zstep;rewrite (sx32_small err) by lia;zstep;apply evtF_done;reflexivity.
Qed.

Lemma mark_again p out capacity got link top lo gp tp t0 t1 t2 E a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R old :
  let sp:=top + -208 in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> 0<=got<2^31 ->
  rw_cells psegsAS m p [C4 (wz got)] -> rw_cells psegsAS m (p+76) [C4 old] ->
  evtF psegsAS R (fun ms=>exists mf,
     ms=load_state (AddrAS.f_gz_fetch+1000) p out capacity link (wz sp) gp tp t0 t1 t2 E
       (wz got) (wz 11) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf /\
     rw_cells psegsAS mf (p+76) [C4 (wz 1)] /\ rw_cells psegsAS mf p [C4 (wz got)] /\
     munch [(p+76,p+80)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf)
    (load_state (AddrAS.f_gz_fetch+968) p out capacity link (wz sp) gp tp t0 t1 t2 E
       (wz 11) (wz 11) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp (AL & SZ & RV) (FPB & FPS) (low & aligned & high & floor & img) (RIMG & RSTK) MI count have again.
  pose proof (munch_refl [(p+76,p+80)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  assert (apart:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
  unfold sp,HIGHMEM_LO,load_state in *. gr_sv p AL SZ RV FPS.
  zstep;if_false;shz_rd SZ 9;do 2 zstep;if_false.
  do 2 zstep;shz_rd0 SZ SV;do 2 zstep;if_false;zstep;rewrite (sx32_small got) by lia.
  unfold id in ESV;subst SV;apply evtF_done;unfold load_state,shadow_of;eexists;split;[reflexivity|].
  exact (conj again (conj have (conj MU (conj WM MI)))).
Qed.

 
Lemma retry p out capacity got r link top lo gp tp t0 t1 t2 E a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R old :
  let sp:=top + -208 in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> -2^31<=r<0 -> 0<got<2^31 ->
  grd_errnoA p E m R (top+64) -> rw_cells psegsAS m E [C4 (wz 11)] ->
  rw_cells psegsAS m p [C4 (wz got)] -> rw_cells psegsAS m (p+76) [C4 old] ->
  evtF psegsAS R (fun ms=>exists mf,
     ms=load_state (AddrAS.f_gz_fetch+1008) p out 0 link (wz sp) gp tp t0 t1 t2 E
       (wz got) (wz 11) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf /\
     rw_cells psegsAS mf (p+76) [C4 (wz 1)] /\ rw_cells psegsAS mf p [C4 (wz got)] /\
     munch [(p+76,p+80)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf)
    (load_state (AddrAS.f_gz_fetch+808) p out capacity link (wz sp) gp tp t0 t1 t2 E
      (wz r) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp block fp geo foot valid neg count area errno have again.
  eapply evtF_cut;[eapply negative_code with (err:=11);first [eassumption|lia]|]. intros ms ->.
  eapply evtF_cut;[eapply mark_again with (got:=got)(old:=old);first [eassumption|lia]|].
  intros ms (mf & -> & raised & data & writes & wm & inv).
  destruct foot as (RIMG & RSTK). unfold load_state. zstep;brF_f branch;zstep.
  apply evtF_done. exists mf. split;[reflexivity|exact (conj raised (conj data (conj writes (conj wm inv))))].
Qed.

 
Local Lemma error_text p out capacity err link top lo gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R :
  let sp:=top + -208 in
  amem_rng p 248 -> GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> -2^31<=err<2^31 -> grd_errnoA p E m R (top+64) -> rw_cells psegsAS m E [C4 (wz err)] ->
  evtF psegsAS R (fun ms=>exists v1,ms=load_state AddrAS.f___interceptor_trampoline_strerror p out capacity
    (wz (AddrAS.f_gz_fetch+1088)) (wz sp) gp tp t0 t1 t2 E (wz err) v1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)
    (load_state (AddrAS.f_gz_fetch+1072) p out capacity link (wz sp) gp tp t0 t1 t2 E
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp RV (low & aligned & high & floor & img) (RIMG & RSTK) MI er
    (SE & E4 & RE & EFR & EBL & FPE & FPSE) errno.
  ge_facts p E (top+64) SE E4 RE FPSE. ge_rd E SE RDE. unfold sp,load_state,shadow_of.
  zstep. destruct RO as [zero|(covered & nonzero)].
  1: rewrite zero;zstep;if_false.
  2: rewrite (sxb_smallL r0) by lia;zstep;brF_t branch.
  2: do 2 zstep.
  2: replace (Z.land E 7) with (E mod 8) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;reflexivity).
  2: assert (covered_word:E mod 8+3<r0) by (Z.div_mod_to_equations;lia).
  2: assert (offset:0<=E mod 8<8) by (apply Z.mod_pos_bound;lia).
  2: zstep;lts_t.
  all: zstep;rewrite (sx32_small err) by lia;zstep;apply evtF_done;eexists;reflexivity.
Qed.

Theorem report p out capacity got r err link top lo gp tp t0 t1 t2 E a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R :
  let sp:=top + -208 in
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top ->
  mem_inv psegsAS m -> -2^31<=r<0 -> 0<=got<2^31 -> -2^31<=err<2^31 -> (err<>11 \/ got=0) ->
  grd_errnoA p E m R (top+64) -> rw_cells psegsAS m E [C4 (wz err)] ->
  rw_cells psegsAS m p [C4 (wz got)] -> rw_cells psegsAS m (p+76) [C4 (wz 0)] ->
  evtF psegsAS R (fun ms=>exists v1 mf,
    ms=load_state AddrAS.f___interceptor_trampoline_strerror p out capacity (wz (AddrAS.f_gz_fetch+1088)) (wz sp)
      gp tp t0 t1 t2 E (wz err) v1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf /\
    rw_cells psegsAS mf (p+76) [C4 (wz (if err=?11 then 1 else 0))] /\ rw_cells psegsAS mf p [C4 (wz got)] /\
    munch [(p+76,p+80)] m mf /\ wmono psegsAS m mf /\ mem_inv psegsAS mf)
    (load_state (AddrAS.f_gz_fetch+808) p out capacity link (wz sp) gp tp t0 t1 t2 E (wz r) a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc m).
Proof.
  intros sp block fp geo foot valid neg count er reports area code have flag.
  pose proof block as (_ & _ & object).
  eapply evtF_cut;[eapply negative_code with (err:=err);first [eassumption|lia]|]. intros ms ->.
  destruct (Z.eqb_spec err 11) as [->|other].
  - assert (got=0) as -> by tauto. eapply evtF_cut;[eapply mark_again with (got:=0)(old:=wz 0);first [eassumption|lia]|].
    intros ms (mf & -> & raised & data & writes & wm & inv).
    destruct (GzipReadFileErrnoA.after_flag p E R (top+64) m mf 11 block area code writes wm) as [area' code'].
    pose proof foot as (RIMG & RSTK). unfold load_state at 2. zstep;if_true.
    eapply evtF_mono;[eapply error_text with (err:=11);first [eassumption|lia]|].
    intros ms (v1 & ->). exists v1,mf. split;[reflexivity|exact (conj raised (conj data (conj writes (conj wm inv))))].
  - pose proof foot as (RIMG & RSTK).
    pose proof (GzRdOpsWalkKitP.rdk_eqb_s32 err 11 er ltac:(lia) other) as different.
    rewrite sx32_small in different by lia. unfold load_state at 2. zstep. rewrite different.
    eapply evtF_mono;[eapply error_text with (err:=err);first [eassumption|lia]|].
    intros ms (v1 & ->). exists v1,m. split;[reflexivity|exact (conj flag (conj have (conj (munch_refl _ m) (conj (wmono_refl _ m) valid))))].
Qed.

Lemma error_call p out capacity sp gp tp t0 t1 t2 E ptr a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R :
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  evtF psegsAS R (fun ms=>ms=load_state AddrAS.f_gz_error p out (-1) (wz (AddrAS.f_gz_fetch+1108))
    sp gp tp t0 t1 t2 E (wz p) (wz (-1)) ptr a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)
    (load_state (AddrAS.f_gz_fetch+1088) p out capacity (wz (AddrAS.f_gz_fetch+1088))
      sp gp tp t0 t1 t2 E ptr a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof. intros RIMG. unfold load_state. do 5 zstep. apply evtF_done;reflexivity. Qed.

Lemma error_return p out link sp gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R :
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  evtF psegsAS R (fun ms=>ms=load_state (AddrAS.f_gz_fetch+1008) p out (-1) link
    sp gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)
    (load_state (AddrAS.f_gz_fetch+1108) p out (-1) link
      sp gp tp t0 t1 t2 E a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof. intros RIMG. unfold load_state. zstep. apply evtF_done;reflexivity. Qed.

 
Lemma leave_with result p out link top lo gp tp t0 t1 t2 errno a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    fr fc m R junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let sp:=top + -208 in
  GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top -> mem_inv psegsAS m ->
  stk psegsAS m lo sp ->
  rw_cells psegsAS m sp (CB 104 junk :: grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAS R (fun ms=>
    ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz result) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom psegsAS) /\ stk psegsAS m lo top)
    (load_state (AddrAS.f_gz_fetch+1008) p out result link (wz sp) gp tp t0 t1 t2 errno
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros sp (low & aligned & high & floor & img) (RIMG & RSTK) MI ST FR.
  unfold sp,grd_savedA,load_state,HIGHMEM_LO in *. do 14 zstep. zstep. release_frame FR ST top. zstep.
  apply evtF_done. exact (conj eq_refl ST).
Qed.

Lemma leave p out link top lo gp tp t0 t1 t2 errno a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    fr fc m R junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  let sp:=top + -208 in
  GzRdOpsNrLeafPfA.nrl_geoA 208 top lo -> GzRdOpsNrLeafPfA.nrl_fpA R 208 top -> mem_inv psegsAS m ->
  stk psegsAS m lo sp ->
  rw_cells psegsAS m sp (CB 104 junk :: grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAS R (fun ms=>
    ms=MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom psegsAS) /\ stk psegsAS m lo top)
    (load_state (AddrAS.f_gz_fetch+1008) p out 0 link (wz sp) gp tp t0 t1 t2 errno
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof. apply (leave_with 0). Qed.

Lemma full p out capacity link sp gp tp t0 t1 t2 errno a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m R :
  rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  evtF psegsAS R (fun ms=>ms=load_state (AddrAS.f_gz_fetch+1008) p out 0 link sp gp tp t0 t1 t2 errno
        a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)
    (load_state (AddrAS.f_gz_fetch+1004) p out capacity link sp gp tp t0 t1 t2 errno
        a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros RIMG. unfold load_state. zstep. apply evtF_done;reflexivity.
Qed.
