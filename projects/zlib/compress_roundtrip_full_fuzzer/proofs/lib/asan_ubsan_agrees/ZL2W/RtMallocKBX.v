(* B twin (            ,           ;           s2 (c)): carry round j4's                    md5                                  as ZL2W.RtMallocKBX, W5D.MallocCoreJch ->       's W5E.MallocCoreJch (              ) *)
(*               (          ): ZL2W/RtMallocKAX.v from ZL2W/RtMallocKAX.v, stage md5                                  *)
(** * ZL2W.RtMallocKAX — FUZZJ (A1): the malloc callee's K spec at AX (            ,           ;           s3,
             s1: against g-residue's restated K spec, RtM2DefsJKB r-cf2 / r-cf4).  NEW.
    [rta_malloc_AXJK]: RtM2DefsJKB.rta_malloc_specJK at the AX instance (e := RtMSpecA.reffA, env := envAX,
    frame := frameAX, the link RtEnvBXLawsJK2.glk2), generic in the AX runtime fields like RtIendBXJK.
    The source is the runtime's malloc core under an ASan chain, W5D/MallocCoreJch.malloc_coreJch at
    RtMSpecA.a_malloc_k (MALLC; W5D/MallocJch.mallc_RTBA_ch at RTBA): the caller-frame fact cf_uw IS its chain
    premise.  reffA's malloc is that core then [ret (Some (bA p, p))], so the lift is ImplJAProofs' JM_bind, then
    JM_ret at the core's post ghost.
    - env at the post: RtW5AGlueBX.envAXS_w5a (the runtime state's frames, sp0 and shadow view unchanged), the owned
      list grown by the new block (live at the post, apart from every live block of the pre by af_live_disj, apart
      from the shadow by ART_live_place);
    - frame: RtW5AGlueBX.frameAX_w5a over the pre's live list (the core keeps the aclient bytes of the pre), with the
      held slot (r-cf6's pre conjunct: the slot held at the call, so rt_frames = [(rcX_ff c, 5)] by ART_fr_det);
    - the link: the credit falls by mcost n, at most the instance's cost (COSTM); one more live block, one more owned.
    Named hypotheses: the core (MALLC), art_facts (AF), ART_live_place, ART_fr_det, the glue's (KCS KS KC K5 KSH),
    the stack budget (RT_STACK <= cstk RCMalloc), and the cost / need tables' two facts. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtM2Defs RtM2DefsB RtM2DefsJKB GzCallJB RtEnvBXLawsJK2 RtW5AGlueBX RtDeflKitB2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module DCX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Module MCH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJch.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module IJP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJAProofs.
Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.
Module DK2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

(** a byte inside an owned footprint is inside one owned block (RtMemcpyKAX.fp_in_X's text) *)
Lemma fp_in_M : forall (l : list (RMSp.gptr * Z)) a, ~ outside (fp_of RMSp.gaddr l) a ->
  exists q, In q l /\ RMSp.gaddr (fst q) <= a < RMSp.gaddr (fst q) + snd q.
Proof.
  intros l a. unfold fp_of. induction l as [|q l IH]; cbn [map outside]; intros H.
  - exfalso. exact (H I).
  - destruct (Z_le_gt_dec (RMSp.gaddr (fst q)) a) as [L1|L1];
      [destruct (Z_lt_ge_dec a (RMSp.gaddr (fst q) + snd q)) as [L2|L2]|].
    + exists q. split; [left; reflexivity| lia].
    + destruct IH as (q' & Hq' & R); [intros Ho; apply H; split; [lia| exact Ho]|].
      exists q'. split; [right; exact Hq'| exact R].
    + destruct IH as (q' & Hq' & R); [intros Ho; apply H; split; [lia| exact Ho]|].
      exists q'. split; [right; exact Hq'| exact R].
Qed.

Section MallocKAX.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RI.rt_sig.
Local Notation rts := (RI.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.
Variable cstk : RtM2Defs.rt_callee -> Z.
Variable cost_ma : list (RMSp.gptr * Z) -> Z -> Z.
Variable need_ma : list (RMSp.gptr * Z) -> Z -> Z.

(** the             runtime's malloc core under a chain (MallocJch.mallc_RTBA_ch at RTBA) *)
Hypothesis MALLC : MCH.malloc_coreJch step nexit silent MR RT PRG.ps_so RMSA.a_malloc_k.
Hypothesis AF : RI.art_facts RT.
(** RtEnvBXLawsJK2's placement fact (the new block is apart from the shadow) and RtEnvAXFs's frames fact *)
Hypothesis ART_live_place : forall Σ m p n, RI.ART RT Σ m -> In (p, n) (RI.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= RI.rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), RI.ART RT Σ m -> RI.ART RT Σ' m -> RI.rt_frames RT Σ = RI.rt_frames RT Σ'.
(** RtW5AGlueBX's instance facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a -> RI.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  RI.rt_frames RT Σ' = RI.rt_frames RT Σ -> RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ -> RI.rt_vsh RT Σ' = RI.rt_vsh RT Σ ->
  ((RI.rt_sp0 RT Σ - RI.STACK_WIN <= x < RI.USTACK_TOP)
   \/ (exists p n, In (p, n) (RI.rt_live RT Σ) /\ In (p, n) (RI.rt_live RT Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  RI.rt_frames RT Σ = [(f, 5%nat)] -> RI.rt_frames RT Σ' = RI.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  RI.ART RT Σ m -> RI.ART RT Σ' m' -> RI.rt_frames RT Σ' = RI.rt_frames RT Σ -> RI.rt_sp0 RT Σ' = RI.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), RI.ART RT Σ m -> sha_consts m.
(** the instance's tables: the malloc's stack, its credit cost covers the runtime's, it needs a live slot *)
Hypothesis MSTK : RI.RT_STACK <= cstk RtM2Defs.RCMalloc.
Hypothesis COSTM : forall O n, RI.mcost n <= cost_ma O n.
Hypothesis NEEDM : forall O n, 1 <= need_ma O n.
Local Notation ffheldX := (ffheldAX (St := PRG.PState) rts (RI.ART RT) (RI.rt_frames RT) rt_flag5).

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

Theorem rta_malloc_AXJK :
  @RtM2DefsJKB.rta_malloc_specJK step nexit silent MR RT PRG.PState RMSp.gptr rcX RMSA.reffA RMSp.gaddr
    envX (frameAX (St := PRG.PState)) cstk glk2X cost_ma need_ma (ffrAX (St := PRG.PState)) ffheldX.
Proof.
  unfold RtM2DefsJKB.rta_malloc_specJK, GzCallJB.call_contractJ2c.
  intros kcr rrm O n COST ROOM NR.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros HE HG PRE CF LOS SPA FRM0.
  cbv beta in PRE. destruct PRE as (EA0 & FF & HFR & HHD).
  pose proof HG as ((GLX & KC1 & RM1) & CE1).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  (* the held slot (r-cf6) is the env's runtime frame *)
  assert (FR1 : RI.rt_frames RT Σ = [(rcX_ff c, 5%nat)]).
  { destruct HHD as (EFF & Σ0 & AR0 & FR0 & _). subst FF. rewrite (ART_fr_det Σ Σ0 m ART0 AR0). exact FR0. }
  pose proof (RI.af_sp0_range RT AF Σ m ART0) as SP0R.
  (* the core's premises *)
  assert (TPE : tp = Z_to_bv 64 DDF.TP_A) by (rewrite ETP; reflexivity).
  assert (LV : Z.of_nat (length (RI.rt_live RT Σ)) < RI.LIVE_MAX) by (pose proof (NEEDM O n); lia).
  assert (CR : RI.mcost n <= RI.rt_credit RT Σ) by (pose proof (COSTM O n); lia).
  assert (CALL : RI.call_ok RT Σ m sp lo).
  { unfold RI.call_ok. split; [exact STK0|]. split; [unfold STACK_WIN_X, RI.STACK_WIN in *; lia|].
    split; [lia|]. split; [unfold RI.USTACK_TOP in *; lia| exact SPA]. }
  assert (NR' : 1 <= n <= 2 ^ 30) by (unfold RtM2DefsB.RT_MALLOC_MAX in NR; lia).
  unfold RtM2DefsJKB.cf_uw in CF.
  (* reffA's malloc: the core, then the wrapped pointer *)
  cbn [RtMProg.e_malloc RMSA.reffA]. unfold RMSA.g_malloc_sA.
  eapply (IJP.JM_bind step nexit silent MR RT).
  { exact (MALLC Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             s n lo NR' EA0 TPE LV CR ART0 MI0 CALL CF). }
  intros p0 s' Σ' ms' (m' & RET & AFT & PRES & WR & ACC & ELV & EFR & ESP & EVS & ECR & P0 & P16 & PU & SO).
  apply (@JM_ret step nexit silent MR RT PRG.PState).
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & WM & STK').
  set (q := (RMSA.bA p0, p0) : RMSp.gptr).
  assert (EQA : RMSp.gaddr q = p0) by reflexivity.
  assert (LIN : In (p0, n) (RI.rt_live RT Σ')) by (rewrite ELV; left; reflexivity).
  (* the new block is apart from every live block of the pre *)
  assert (DSJ : forall p2 n2, In (p2, n2) (RI.rt_live RT Σ) -> p0 + n <= p2 \/ p2 + n2 <= p0).
  { intros p2 n2 H2. exact (RI.af_live_disj RT AF Σ' m' p0 n p2 n2 [] (RI.rt_live RT Σ) ART' ELV H2). }
  pose proof (ART_live_place Σ' m' p0 n ART' LIN) as (PL1 & PL2 & PL3).
  (* env at the post *)
  assert (LIB' : LLA.LIB_A m').
  { apply (LLA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a). right; left. exact (proj1 (DCX.LIB_img _ Ha)). }
  assert (INCL' : incl (map (oblk RMSp.gaddr) ((q, n) :: O) ++ rcX_live c) (RI.rt_live RT Σ')).
  { rewrite ELV. intros x Hx. cbn [map] in Hx. destruct Hx as [<-|Hx]; [left; reflexivity| right; exact (INCL x Hx)]. }
  assert (ND' : List.NoDup (map (oblk RMSp.gaddr) ((q, n) :: O) ++ rcX_live c)).
  { cbn [map app]. constructor; [| exact ND].
    intros Hin. pose proof (INCL _ Hin) as Hl. destruct (DSJ p0 n Hl) as [H|H]; lia. }
  assert (APO' : Forall apart_shA (fp_of RMSp.gaddr ((q, n) :: O))).
  { cbn [fp_of map]. constructor; [exact PL3| exact APO]. }
  assert (ENVS' : glXP Σ' c s' m' ((q, n) :: O) sp tp lo).
  { exact (GLU.envAXS_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m' O ((q, n) :: O) sp tp lo
             Σ Σ' GLX ART' MI' STK' EFR ESP EVS INCL' ND' APO' LIB'). }
  (* frame: the core keeps the pre's aclient bytes *)
  assert (FRAME : frameAX (St := PRG.PState) c s s' m m' sp []).
  { apply (GLU.frameAX_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m m' O sp tp lo Σ Σ' []
             (RI.rt_live RT Σ) GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. apply INCL. apply in_or_app. right. exact Hx.
    - intros x Hx. exact Hx.
    - intros x Hx. rewrite ELV. right. exact Hx.
    - intros a HC _. exact (PRES a HC).
    - intros a _ _ W. exact (WM a W). }
  (* keeps: the owned blocks are live at the pre, so aclient *)
  assert (KEEP : keeps psegs (fp_of RMSp.gaddr O) m m').
  { intros xw Hx. destruct (fp_in_M O (bv_unsigned xw) Hx) as (r & Hr & Rr).
    assert (Hl : In (oblk RMSp.gaddr r) (RI.rt_live RT Σ)) by (apply INCL; apply in_or_app; left; apply in_map; exact Hr).
    assert (EQ : m' xw = m xw).
    { apply PRES. right; right; left. exists (RMSp.gaddr (fst r)), (snd r). split; [exact Hl| lia]. }
    split; [exact EQ|]. intros W. unfold wview in *. rewrite EQ. exact W. }
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem]. cbv beta iota.
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    rewrite EQA. split; [reflexivity|]. split; [lia|]. split; [unfold RI.USTACK_TOP in PU; lia|].
    split; [exact WR|]. split; [exact (DK2.wr_at_bytesA m' p0 n ltac:(lia) WR)|].
    rewrite Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv.
    destruct Hiv as (r & <- & Hr). cbn [fst snd].
    assert (Hl : In (oblk RMSp.gaddr r) (RI.rt_live RT Σ)) by (apply INCL; apply in_or_app; left; apply in_map; exact Hr).
    destruct (DSJ _ _ Hl) as [H|H]; cbn [oblk fst snd] in H; [left| right]; lia.
  - split; [split; [exact ENVS'| split]|].
    + rewrite ECR. pose proof (COSTM O n). lia.
    + rewrite ELV. cbn [length]. lia.
    + rewrite <- CE1. unfold RI.rt_ceil. rewrite EVS. reflexivity.
Qed.
End MallocKAX.
