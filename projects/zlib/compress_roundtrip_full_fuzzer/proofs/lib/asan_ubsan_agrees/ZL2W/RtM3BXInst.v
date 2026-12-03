(*                           (B 1.4,           s1): b8's RtM3BXInst (        ) at 1.4: the uncompress2 slot HU2J_B5
   takes the WIDE RTCA core W5E.RtcaMallocJw.mallc_RTCA_chw (      's B twin,           s1; my ASan RtM3AXInst r4w1's
   move), and isr's init law is unit-d's          RtIInitRepBX.isrA_init14 (      ; was isrA_init_kept). DRAFT: it
   builds over b9 with       's rows. *)
(** * ZL2W.RtM3BXInst — B2: B1's wired M3 (RtM3BXAll.m3BX_all) at W5E's RTBA instance with EVERY slot filled by a cut
      B prover (       ,           ;           s6 item 7:           's B map row 7;           s3b: fill INFJ_CA, ICOST_OK,
      DPATHG and the rep, name none of them).  NEW.
    The instance (the B twin of        's          RtFuzzJAXA5): step / nexit / silent / MR := ZL2.RtPairA.nstep_ok /
    Lib.Nodes.nexit / ZL2.RtPairSim.mem_node / W5D.JInstS.MRS at RT := W5E's RTBA; rt_cstatic :=
    W5E.CstaticNeA.client_static_ne (the KFIX statics, as at A); cu / u2win := ZL2W.RtCuSpec.cu_spec / u2win_spec;
    ri_bB :=        's RtCostRowsBX.ri_bBX.
    - [ART_fr_nil_B]: RtFuzzJBX's ART_fr_nil at RTBA, by one rewrite of W5E/RtcGlueA.ART_fr_det_RTBA.
    - DEFLATEK / DEFLATEK5 := ZL2W/RtDeflNeBX.rtba_deflate_B5ne / rtba_deflate_file_B5ne (my own text,           s2: the
      B twin of       's            section 6 at rt_cstatic := client_static_ne;         's RtcaDeflTopI tops are at
      client_static, which is not this rt_cstatic).
    - [INFJA_B5]:        's          RtInflJCB.INFJ_CA_B at icost := g-residue's        RtO3IcostBX.icostMB (= M_win),
      ICOST_OK := RtO3IcostBX.o3_ICOST_OK_BX (its ichg is RtInflJAB.ichgA, the body of        's ichgAB).
    - [HU2J_B5] / [HC2J_B5]:        's RtU2JBX.HU2J_BXC (MALLCH_CA / FREEC_CA :=        / bfree's W5E RtcaMallocJ.mallc_RTCA_ch
      / RtcaFreeJ.freec_RTCA_closed, R / RD := W5B.A.Zc_zrdA.RCA / RCA_i, HCU / HUW := eq_refl) and         's
      RtC2JBX.HC2J_BXC (MALLC_CA := RtcaMallocJ.mallc_RTCA, DPATHG :=        's W5BD/G/Zg_defl_pathBrB6 form).
    - [m3BX_B5F]: RtM3BXJK.M3_T at the instance, by exact of m3BX_all with every binder filled:
        SDF :=         UB_rt_settings_decode_pf.rtb_settings_decode_proofF; KCS / ERRNS := CstaticNeA.KCS_ne / ERRNS_ne;
        MALLCH / FREECH / MALLC / FREEC := W5E MallocJch.mallc_RTBA_ch / FreeJch.freec_RTBA_closed_ch /
          MallocJRtba.mallc_RTBA / FreeJClosed.freec_RTBA_closed; MR_mat / MR_clV := JInstS.MRS_mat / W5E MR_clV_MRS;
        NW_HC2 :=         HC2_BX; isr / isown and their laws :=         RtIRepBX.isrA / isownA, RtIInitRepBX.isrA_init_kept,
          RtIRepBX.isownA_iW / isrA_keep / isownA_len, RtIEndRepBX.isrA_end; NL_HRI :=          HRI_BX;
        CHKM_R := RtM2FileBX.CHKM_R_F; CHKM_MOVE / CHKOK :=         W5E RtbaChkA.chkm_move_RTBA / chkok_RTBA;
        cost_deflate / cneed_deflate / dpot (both chains) := bx-r4 RtDeflBXJK.costF / needF / (dpotF o snd), all 0;
        need_icw / need_icf := 1 ([need_icwB] / [need_icfB]; infl_needAX is 1, so NTIE / NTIEF are le_refl 1);
        ipot := RtIchgCapBX.ipot_win M_win, nmw := M_win (       's ICK_B5 / ICKF_B5 fix both), ICN := [ICN_B5] (icostMB
          is M_win), HNWM := [HNWM_B5]; nmx :=         M_BX; HNW / HNMX := HNW_BX / HNMX_BX; HND by [ND0_B5] (needF is 0);
        IP0 := [IP0_B5]; DP0 by le_refl (dpotF is 0); HPOT := HPOT_BX at [IPLE_B5]; NPOT54 / NPOT52 := NPOT54_BX /
          NPOT52_BX at isownA_len; OPNJ / READJH / CLSJ :=         DrvJRtbaB.OPNJ_RTBA / READJH_RTBA / CLSJ_RTBA;
        ICK / ICKF :=         RtIcBXInst.ICK_B5 / ICKF_B5 over [INFJA_B5].
    Every slot is a term, so a slot whose type differs fails here, at the build. No Module alias. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Nodes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_state.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairSim.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MrsVmgrowA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocJch OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeJch.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocJRtba OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeJClosed.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaMallocJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaFreeJ.
(* [        B 1.4] the wide RTCA malloc core (      's NEW W5E/RtcaMallocJw) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaMallocJw.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaChkA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_pathBrB6.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_zrdA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflNeBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.UB_rt_settings_decode_pf.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JBX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2JBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIInitRepBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIEndRepBX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsKBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3IcostBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJCB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIcBXInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3BXJK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3BXAll.
(* the closed fstat / getcwd K specs at the instance *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FstatKRtbaB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.GetcwdKRtbaB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section B5.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.AsanRes} {LAY : layoutA}.
Local Notation RTBA := (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbArA.RTBA CE__ AR__ LAY).
Local Notation gptr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr.
Local Notation nstep := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairA.nstep_ok.
Local Notation nexitN := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Nodes.nexit.
Local Notation mnode := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtPairSim.mem_node.
Local Notation MRSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp.
Local Notation CNE := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.client_static_ne.
Local Notation cuS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec.
Local Notation u2S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.u2win_spec.
Local Notation zA := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.rzc_specA cuS u2S).
Local Notation Mw := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win.
Local Notation ipotB := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ipot_win
                           OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win).

(** ** 1. RtFuzzJBX's ART_fr_nil, word for word at RT := RTBA *)
Lemma ART_fr_nil_B : forall (Σ Σ' : rts RTBA) (m : mem), ART RTBA Σ m -> ART RTBA Σ' m ->
  rt_frames RTBA Σ' = [] -> rt_frames RTBA Σ = [].
Proof.
  intros Σ Σ' m H H' E. rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcGlueA.ART_fr_det_RTBA Σ Σ' m H H').
  exact E.
Qed.

(** ** 2. The J bridges' slots (       's HU2J_BXC,         's HC2J_BXC) and inflate's INFJ at RTCA (        ) *)
Definition HU2J_B5 :=
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtU2JBX.HU2J_BXC CE__ AR__ LAY nstep nexitN mnode MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp_mat (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY)
    (* [        B 1.4] the WIDE core at RTCA (      's B twin of               's RtcaMallocJw), as my ASan RtM3AXInst *)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaMallocJw.mallc_RTCA_chw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaFreeJ.freec_RTCA_closed OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_zrdA.RCA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zc_zrdA.RCA_i
    cuS u2S (fun cb n => eq_refl) (fun cb n => eq_refl).

Definition HC2J_B5 :=
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtC2JBX.HC2J_BXC CE__ AR__ LAY nstep nexitN mnode MRSp
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp_mat (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.mr_pcl_RTCA CE__ AR__ LAY)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaMallocJ.mallc_RTCA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtcaFreeJ.freec_RTCA_closed OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_pathBrB6.defl_pathgB4_dinvq6G cuS u2S.

Definition INFJA_B5 :=
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtInflJCB.INFJ_CA_B CE__ AR__ LAY cuS u2S
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3IcostBX.icostMB
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3IcostBX.o3_ICOST_OK_BX.

(** ** 3. The cost rows at the instance values (need 1, potentials ipot_win M_win and 0, caps M) *)
Definition need_icwB (Ob : list (gptr * Z)) (pl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.rt_plan) (fuel : nat)
  (r : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.mrun zA) (R PL PE MV : Z) (exp : list Z) : Z := 1.
Definition need_icfB (Ok : list (gptr * Z)) (pl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtLoop.rt_plan) (fuel : nat)
  (r : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.mrun zA) (R PL MV : Z) : Z := 1.

Lemma IP0_B5 : forall is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.zIS zA, 0 <= ipotB is.
Proof.
  intros is. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ipot_win.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.ii_w is);
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win; lia.
Qed.

Lemma IPLE_B5 : forall is : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMProg.zIS zA,
  ipotB is <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.M_BX.
Proof.
  intros is. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.ipot_win_le Mw is) as H.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.M_BX.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIchgCapBX.M_win in H |- *. lia.
Qed.

Lemma ND0_B5 : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.M_BX.
Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.M_BX. lia. Qed.

Lemma ICN_B5 : forall n room : Z, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3IcostBX.icostMB n room <= Mw.
Proof. intros n room. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3IcostBX.icostMB. lia. Qed.

Lemma HNWM_B5 : Mw <= Mw.
Proof. lia. Qed.

(** ** 4. B's final M3: m3BX_all with every binder filled *)
Theorem m3BX_B5F : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3BXJK.M3_T CE__ AR__ LAY CNE nstep nexitN mnode MRSp cuS u2S
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.ri_bBX.
Proof.
  exact (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM3BXAll.m3BX_all CE__ AR__ LAY
    CNE nstep nexitN mnode MRSp OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5D.JInstSP.MRSp_mat cuS u2S
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.ri_bBX
    (* PlanChainBX's *)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.UB_rt_settings_decode_pf.rtb_settings_decode_proofF
    (* WholeBX's *)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.KCS_ne
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocJch.mallc_RTBA_ch OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeJch.freec_RTBA_closed_ch OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    HC2J_B5 HU2J_B5
    (fun pl data p L Src _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.HC2_BX _ _ _ _ _ _ _ _)
    (* MemBX's *)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.mr_pcl_RTBA CE__ AR__ LAY)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocJRtba.mallc_RTBA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FreeJClosed.freec_RTBA_closed OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.JInstSPK.artm_kbl_ok)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA
    (* [        B 1.4] unit-d's          (      ): the 1.4 form, no kept-bytes premise *)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIInitRepBX.isrA_init14
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA_iW
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isrA_keep
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA_len
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIEndRepBX.isrA_end
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsKBX.HRI_BX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FileBX.CHKM_R_F
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaChkA.chkm_move_RTBA CNE)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.costF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.needF
    (fun ds => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.dpotF (snd ds))
    need_icwB ipotB Mw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflNeBX.rtba_deflate_B5ne
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIcBXInst.ICK_B5 CE__ AR__ LAY CNE
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.KCS_ne cuS u2S
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3IcostBX.icostMB INFJA_B5 need_icwB Mw ICN_B5 HNWM_B5
       (fun Ob pl fuel r R PL PE MV exp P p2 p2' => Z.le_refl 1))
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.M_BX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.HNW_BX
    (fun O1 O2 pq kq ds S0 P Q room fl din p1 p2 => ND0_B5)
    IP0_B5 (fun ds => Z.le_refl 0)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.HNMX_BX
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.HPOT_BX zA
       (fun ds => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.dpotF (snd ds)) ipotB
       (fun ds => Z.le_refl 0) IPLE_B5)
    (fun Ob pl fuel2 r2 R PL PE MV2 exp2 =>
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.NPOT54_BX cuS u2S
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA_len r2)
    (* FileBX's *)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.RtbaChkA.chkok_RTBA
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.ERRNS_ne
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.OPNJF_RTBAP
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.READJH_RTBAP
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.CLSJ_RTBAP
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.costF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.needF
    (fun ds => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.dpotF (snd ds))
    need_icfB ipotB Mw OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.M_BX
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflNeBX.rtba_deflate_file_B5ne
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIcBXInst.ICKF_B5 CE__ AR__ LAY CNE
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.ERRNS_ne
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.DrvJRtbaBP.READJH_RTBAP
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.CstaticNeA.KCS_ne cuS u2S
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtO3IcostBX.icostMB INFJA_B5 need_icfB Mw ICN_B5 HNWM_B5
       (fun eb Ok pl fuel r R PL MV P p2 p2' => Z.le_refl 1))
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.HNW_BX
    (fun O1 O2 pq kq ds S0 P Q room fl din p1 p2 => ND0_B5)
    IP0_B5 (fun ds => Z.le_refl 0)
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.HNMX_BX
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.HPOT_BX zA
       (fun ds => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflBXJK.dpotF (snd ds)) ipotB
       (fun ds => Z.le_refl 0) IPLE_B5)
    (fun Obs pl fuel2 r2 R PL MV2 =>
       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCostRowsBX.NPOT52_BX cuS u2S
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.isownA_len r2)
    (* FileBX's two K premises FSTATKX / GETCWDKX, closed at the instance *)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.FstatKRtbaB.fstatK_RTBAP CE__ AR__ LAY)
    (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.GetcwdKRtbaB.getcwdK_RTBAP CE__ AR__ LAY)).
Qed.
End B5.
