(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateResetLabelsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2 InflateSync.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation fpk:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA:=ArmKitPA.mfSA.
#[local] Abbreviation MDA:=(MD PStateA aptrA zt zobj).
#[export] Abbreviation SA15_RET_WI:=InflateResetLabelsAU.WI.
#[export] Abbreviation SA15_RET_NOTE:=InflateResetLabelsAU.NOTE.
#[export] Abbreviation SA15_RET_R0:=InflateResetLabelsAU.IR.
#[export] Abbreviation SA15_RET_R2:=InflateResetLabelsAU.IR2.
#[export] Abbreviation SA15_FMT:=InflateResetLabelsAU.FMT.
Section Definitions.
Context {rc:runConstT}. Variable RESV:list (Z*Z).
Variable librep:mem->DS->list Z->list (aptrA*Z*Z)->list(aptrA*Z*Z)->Prop.
Variable hp:option zobj->Z->Prop. Variable AI:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation dmA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV).
  #[local] Abbreviation dfA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD.

  Definition mWI15 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.want_inf dmA dfA psa_so set_so_psa.
  Definition mIR15 (z : zstrm) (st : inflate_state) : MDA (inflate_state * zstrm * Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) dmA dfA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateSync.inflateResetH_m hk st z).
  Definition mIR2_15 (z : zstrm) (st : inflate_state) (nwb : Z) : MDA (inflate_state * zstrm * Z) :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (T:=zt) (H:=zobj) dmA dfA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
      (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflateReset2_m hk st z nwb).
  Definition mNT15 (ln : list Z) : MDA unit := znote psa_so set_so_psa ln.

  Definition ctx15 (F : actxA) (FB : Z) (sv : list word) : Prop :=
    actx_okA F /\ ac_sp F = ac_s1 F + SAU_DS_FRAME
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC)
    /\ length sv = 13%nat
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV.
  Definition frame15 (F : actxA) (FB : Z) (sv : list word) (hw : word) (m : mem) : Prop :=
    (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ rw_cells psegsAUS m (ac_s1 F + 112) [C8 hw].
  Definition st15c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) (sv : list word)
      (hw : word) : Prop :=
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ frame15 F FB sv hw m /\ dfkA FB m.
  Definition st15 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word) (hw : word) : Prop :=
    exists c : vmc, st15c F FB RNG d s m c sv hw.
  Definition room15 (d0 : DS) (k : Z) (d : DS) : Prop := arm_roomA d0 /\ gz_roomSAU d0 /\ mfSA k d0 d /\ dinv d.
  Definition ret15 (F : actxA) (FB : Z) (rcw : word) (RET : Z) (a0 s6 s7 s8 s9 s10 s11 : word) (fc' : bv 32) (m' : mem)
      (ms' : machine_state) : Prop :=
    exists (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word),
      ms' = MS (arm_regsSAU F FB rcw ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz RET) fc' None m' (seg_rom psegsAUS).

  Definition src15 (d : DS) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) (pv : Z) (hw : word) : Prop :=
    0 < pv < 2^64 /\ hw = wz hnv /\ (slot < 16)%N /\ 0 <= hnv < 2^64
    /\ nthN slot (d_h d) h_empty = {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}
    /\ nthN slot (pws c) 0 = pv.

  Definition wi_post15 (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (m : mem) (sv : list word) (s6 s7 s8 s9 s10 s11 : word)
      (w : option (N * Z * zstrm * inflate_state)) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (pv : Z) (hw : word) (fc' : bv 32) (m' : mem) (c' : vmc),
         ret15 F FB (wz 2) SA15_RET_WI (wz pv) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st15c F FB RNG' d' s' m' c' sv hw
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room15 d 21 d'
         /\ match w with
            | None => pv = 0
            | Some (slot, hnv, z, st) => src15 d' c' slot hnv z st pv hw
            end.

  Definition hrefile15 (d : DS) (slot : N) (hnv : Z) (z : zstrm) (st : inflate_state) : DS :=
    sd_h d (set_nthN slot (d_h d)
      {| h_kind := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_INF; h_p := Some (ZO_inf z st); h_n := hnv |}).
  Definition ir_post15 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv pv : Z)
      (s6 s7 s8 s9 s10 s11 : word) (r : inflate_state * zstrm * Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret15 F FB (wz 0) SA15_RET_R0 (wz (snd r)) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= snd r < 2^31
         /\ st15c F FB RNG' (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))) s' m' c' sv (wz hnv)
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room15 d0 23 (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))).
  Definition ir2_post15 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (slot : N) (hnv pv : Z)
      (s6 s7 s8 s9 s10 s11 : word) (r : inflate_state * zstrm * Z) (d' : DS) (s' : PStateA) (RNG' : footprint)
      (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (fc' : bv 32) (m' : mem) (c' : vmc),
         ret15 F FB (wz 1) SA15_RET_R2 (wz (snd r)) s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ -2^31 <= snd r < 2^31
         /\ st15c F FB RNG' (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))) s' m' c' sv (wz hnv)
         /\ nthN slot (pws c') 0 = pv
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room15 d0 23 (hrefile15 d' slot hnv (snd (fst r)) (fst (fst r))).
  Definition nt_post15 (F : actxA) (FB : Z) (RNG : footprint) (d0 : DS) (m : mem) (sv : list word) (rcw : word)
      (s6 s7 s8 s9 s10 s11 : word) (d' : DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    fpk (ac_L F) RNG RNG'
    /\ exists (a0 : word) (fc' : bv 32) (m' : mem) (hw' : word),
         ret15 F FB rcw SA15_RET_NOTE a0 s6 s7 s8 s9 s10 s11 fc' m' ms'
         /\ frm0 fc' /\ st15 F FB RNG' d' s' m' sv hw'
         /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
         /\ room15 d0 24 d'.
End Definitions.
