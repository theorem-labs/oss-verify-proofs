(*               (          ): ZL2W/RtIinitBXJK.v from ZL2W/RtIinitAXJK.v, stage md5                                  *)
(* [B14]                         DEV d1 (b9 red l.149, unit-d       ): the A text's [A14] hunks at B. ISR_INITA takes             's ibr_repR14 (RtIinitJ14B_cells: the round trip's allocator IBR_ZALLOC / IBR_ZFREE, opaque 0) in place of ibr_repR + iar_keptR, the premise list of unit-d's isrA_init14 (         RtIInitRepBX); RtIinitJB 1.4's post is read as (.. REP & LEN & ADL), KEPT dropped; the PRIV cells are ibr_privR14 / ibr_adler14; ZSTK 160 -> 256. *)
(** * ZL2W.RtIinitBXJK — the AX inflate init twin's K bridge (g-residue,           ;           "init / end twins").  NEW.
    [rta_iinit_AXJK]: RtM2ZDefsJKB.rta_iinit_specJK at the AX instance (env envAX, link glk2, cost mcost 7176, need 1),
    from ZL2W/RtIinitJB.inflateInit2_JA by JM_mono, with the glue RtW5AGlueBX (frameAX_w5a at the pre's live list,
    envAXS_w5a) and RtDinitBXJK's env facts.  The inflate stream rep is ABSTRACT here: [isr] / [isown] are section
    variables with the two facts this arm reads, named so the AX rep can be defined later and discharge them
    (          owner question; pc-inflate         the rep must meet W5AR/AI/Z_zriA.zr_iA at the         inflate call):
    - [ISR_INITA]: inflateInit2_'s post cells (       's ibr_repR; at 1.4             's ibr_repR14) give isr of the model's fresh state;
    - [ISOWN_A]: the fresh state owns its one block, the state, at 7176 bytes.
    Other named hypotheses: RtIinitJB's (AF MALLC MR_mat MR_clV MSET; V class since           ,          ), AXF, the glue's (KCS KS KC K5 KSH), ART_fr_det,
    ART_live_place, H_VER (the version byte's shadow, as the dinit bridge's), and the instance's
    stack budget [ZSTK].
    r2 (g-residue           , REPLACE;            g-residue carries this file): ISR_INITA takes unit-d's D2 premise
    list (       s3) plus [Z.of_nat (length junk) = 7176] (notes/iinit-len), so the AX rep discharges it
    (RtIInitRepAX.isrA_init_kept, by exact).  Over        's RtIinitJB REPLACE (b663d288): the post's three new
    conjuncts KEPT / LEN / ADL feed it; the raw adler cell is the K pre's S+96 word carried by ADL
    (RtIinitRepA.iz_wb_adler); the five layout facts are [iinit_layAX] from the home, the env and the new block's
    placement. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2ShB RtM2FsB RtEnvB0 RtEnvB5 RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtShomeB RtM2ZDefsB RtM2ZDefs RtM2ZDefsJKB GzCallJB RtEnvBXLawsJK2 RtW5AGlueBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtIinitJB RtIinitJ14B_cells RtDinitBXJK RtDendBXJK RtM2MemDefs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_ResetR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
(*              B patch (taint): Require of ZL2W/RtIinitRepA dropped; its one lemma is restated below *)
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Module ZI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Module ZHK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Module DCX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Module DDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Module LLA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Module IIR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Module IRR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_ResetR.
Module MCJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.MallocCoreJ.
Module AAc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Module I3I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
Module GR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Module PRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Prog.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module GLU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.
Module DXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDinitBXJK.
Module NXJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDendBXJK.
Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIinitJB.
Module LFc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Module LTc := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Module ZGI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Module ZIA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_iimgA.
Module ZDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Module ZGD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Module ZIF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Module ZAI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Module ZTI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.

(**              B patch (taint,           s1): RtIinitRepA's [iz_wb_adler], restated at B's [ibr_wrap] with the same
    proof (the A text reaches W5A/A/RT_iface through W5A/GzIA/IA_Init, so it is no longer Required) *)
Lemma iz_wb_adlerB : forall wb, ZIF.zs_adler (ZTI.iz_wb wb) = Z.land (IIR.ibr_wrap wb) 1.
Proof.
  intros wb. unfold ZTI.iz_wb, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateInit1.ireset_z.
  lazymatch goal with |- context [Z.eqb ?w 0] => replace w with (IIR.ibr_wrap wb) by reflexivity end.
  destruct (Z.eqb (IIR.ibr_wrap wb) 0) eqn:E; cbn [negb].
  - apply Z.eqb_eq in E. rewrite E. reflexivity.
  - reflexivity.
Qed.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Definition iinit_costAX (O : list (RMSp.gptr * Z)) (S iwb : Z) : Z := RI.mcost 7176.
Definition iinit_needAX (O : list (RMSp.gptr * Z)) (S iwb : Z) : Z := 1.

(** r2: ISR_INITA's five layout facts (W5A/A/ZG_irep.ilay_okA's, at the fresh state) from the stream's home in the
    held fake frame, the env's placement of the frame, and the new block's placement (ART_live_place, and AF's
    live-vs-frame range) *)
Lemma iinit_layAX : forall (S A FF : Z),
  RTA_SEGTOP <= S -> S mod 8 = 0 -> FF <= S -> S + 112 <= FF + rta_ff_size - 8 -> FF + rta_ff_size <= UTOP ->
  ((RTA_SEGTOP <= FF /\ FF + rta_ff_cls <= shad 0) \/ SHTOP <= FF) ->
  0 < A -> A mod 16 = 0 -> A + 7176 < RI.USTACK_TOP -> RTA_SEGTOP <= A -> apart_shA (A, A + 7176) ->
  (A + 7176 <= FF \/ FF + rta_ff_cls <= A) ->
  ZGI.ichunk_ok ZIA.haII A 7176 /\ ZGI.istrm_ok ZIA.haII S /\ ZDR.apart S 112 A 7176 /\ ZGD.sh_apart S A 7176
  /\ ZGD.sh_apart S S 112.
Proof.
  intros S A FF SL S8 HS1 HS2 FFU FFR A0 A16 AT AL ASH AFF.
  assert (ET : ZGI.ii_top ZIA.haII = RTA_SEGTOP) by reflexivity.
  unfold ZGI.ichunk_ok, ZGI.istrm_ok, ZDR.apart, ZGD.sh_apart. rewrite ET.
  unfold apart_shA, SHTOP in *. cbn [fst snd] in ASH.
  unfold shad, SHB, UTOP, RI.USTACK_TOP, RTA_SEGTOP, rta_ff_size, rta_ff_cls in *.
  split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
Qed.

Section IinitAXJK.
Context {CE__ : Ceiling} {AR__ : RMSA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RI.rt_sig.
(** ZL2W/RtIinitJB's hypotheses *)
Hypothesis AF : RI.art_facts RT.
Hypothesis MALLC : MCJ.malloc_coreJ step nexit silent MR RT PRG.ps_so RMSA.a_malloc_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> AAc.same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.vmgrow_stable MR RT.
Hypothesis MSET : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.memset_icontractV RT RI.e_asan_memset.
(** the runtime's live addresses are distinct (the post's NoDup) *)
Hypothesis AXF : ZAK.art_xfacts RT.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation zA := (RMSA.rzc_specA cu u2win).
Local Notation rts := (RI.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** the inflate stream rep, abstract, with the two facts this arm reads *)
Variable isr : RMP.zIS zA -> mem -> Z -> Prop.
Variable isown : RMP.zIS zA -> list (RMSp.gptr * Z).
Hypothesis ISR_INITA : forall (m : mem) (S A wb : Z) (junk : list byte),
  IIR.ibr_wb_ok wb ->
  RtIinitJ14B_cells.ibr_repR14 m S A wb IIR.IBR_ZALLOC IIR.IBR_ZFREE 0 ->
  (* [B14] no kept bytes at 1.4: inflateInit2_ memsets the state *)
  Z.of_nat (length junk) = 7176 ->
  (IIR.ibr_wrap wb = 0 -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (ZIF.zs_adler (ZAI.iz_z (ZTI.zi_init_wb wb))))]) ->
  ZGI.ichunk_ok ZIA.haII A 7176 -> ZGI.istrm_ok ZIA.haII S -> ZDR.apart S 112 A 7176 -> ZGD.sh_apart S A 7176 ->
  ZGD.sh_apart S S 112 ->
  isr (I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) wb) m S.
Hypothesis ISOWN_A : forall (j : list Z) (A wb : Z), isown (I3I.iW j (RMSA.bA A, A) wb) = [((RMSA.bA A, A), 7176)].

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
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), RI.ART RT Σ m -> RI.ART RT Σ' m -> RI.rt_frames RT Σ = RI.rt_frames RT Σ'.
Hypothesis ART_live_place : forall Σ m p n, RI.ART RT Σ m -> In (p, n) (RI.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= RI.rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
(** live blocks lie apart from the held frame: AF's af_frames_range at the K entry's one frame (          ,
                   witness table option (a): one runtime premise fewer, and it holds at RTC as well) *)
Lemma live_ff_apart_AF : forall Σ m p n f, RI.ART RT Σ m -> In (p, n) (RI.rt_live RT Σ) ->
  RI.rt_frames RT Σ = [(f, 5%nat)] -> p + n <= f \/ f + rta_ff_cls <= p.
Proof.
  intros Σ m p n f AR Hp FR.
  assert (Hf : In (f, 5%nat) (RI.rt_frames RT Σ)) by (rewrite FR; left; reflexivity).
  pose proof (RI.af_frames_range RT AF Σ m f 5%nat AR Hf) as (_ & _ & _ & FL).
  pose proof (FL p n Hp) as H. change (RI.fs_size 5) with 2048 in H. unfold rta_ff_cls. lia.
Qed.
Hypothesis H_VER : forall (Σ : rts) (m : mem), RI.ART RT Σ m -> acc psegs m RtM2ZDefsB.RZA_VERSION 1.
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : 256 + RI.RT_STACK <= zstk RtM2ZDefs.ZIInit.   (* [B14]: B 1.4 needs 224 (RtIinitJB's pre: 80 + 144); 256 is W5E/RtStkA.ZSTK_iinitA, the form RtRunInitKB passes by exact *)

Local Notation envX := (envAX (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := PRG.PState) RMSp.gaddr rts (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT) (RI.rt_sp0 RT)
                        (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := PRG.PState) RT RMSp.gaddr (RI.ART RT) (RI.rt_live RT) (RI.rt_frames RT)
                          (RI.rt_sp0 RT) (RI.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St := PRG.PState) rts (RI.ART RT) (RI.rt_frames RT) rt_flag5).

Theorem rta_iinit_AXJK :
  @RtM2ZDefsJKB.rta_iinit_specJK step nexit silent MR RT PRG.PState RMSp.gptr rcX zA RMSp.gaddr
    envX (frameAX (St := PRG.PState)) (clientAX (St := PRG.PState)) zstk isr isown glk2X iinit_costAX iinit_needAX
    (ffrAX (St := PRG.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJKB.rta_iinit_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm O S iwb COST NEED.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & -> & -> & -> & (j52 & jdt & jrs & ZI0) & S0 & S64 & RIWB & IOK & (CLI & S8) & HOME & ACC).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (DXJ.held_frames_AX RT rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (RI.af_sp0_range RT AF Σ m ART0) as SP0R.
  destruct (DXJ.zinit_recastA m S j52 jdt jrs ZI0) as (ti & no & ao & to & p1 & p2 & jmsg & jstate & j24 & ZS).
  assert (TPE : tp = Z_to_bv 64 DDF.TP_A) by (rewrite ETP; reflexivity).
  assert (ING : In (rcX_ff c, 5%nat) (RI.rt_frames RT Σ)) by (rewrite FR1; left; reflexivity).
  assert (FS5 : RI.fs_size 5 = 2048) by reflexivity.
  assert (LIVB : Z.of_nat (length (RI.rt_live RT Σ)) < RI.LIVE_MAX) by (unfold iinit_needAX in NEED; lia).
  assert (CRED : RI.mcost 7176 <= RI.rt_credit RT Σ) by (unfold iinit_costAX in COST; lia).
  pose proof (IJ.inflateInit2_JA step nexit silent MR RT AF MALLC MR_mat MR_P MSET cu u2win iwb) as JA.
  unfold IJ.inflateInit2_JMstmt in JA.
  specialize (JA Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 iwb) (Z_to_bv 64 RtM2ZDefsB.RZA_VERSION) (Z_to_bv 64 112)
                 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S (rcX_ff c) 5%nat 0 0 ti no ao to p1 p2
                 jmsg jstate j24 lo s IOK eq_refl eq_refl eq_refl eq_refl TPE ZS (DXJ.rva_vby m MI0) (H_VER Σ m ART0) ING HS1
                 ltac:(rewrite FS5; unfold rta_ff_size in HS2; lia) S8 ACC LIVB CRED ART0 MI0 STK0
                 ltac:(unfold STACK_WIN_X in SP0LO; unfold RI.STACK_WIN; lia) ltac:(lia)
                 ltac:(unfold RI.USTACK_TOP in *; lia) SPA).
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  unfold IJ.iinitJ_post in POST.
  destruct POST as (A & junk & ER & (m' & RET & AFT & PRES & PUB & REP & LEN & ADL) & ELV & EFR & ESP & EVS & ECR & A0 & A16 & AT & ESO).
  subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & WM & STK').
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem fst snd Z.eqb].
  rewrite (ISOWN_A (SM.fit 7176 (map bv_unsigned junk)) A iwb).
  set (ON := O ++ [((RMSA.bA A, A), 7176)]) in *.
  (* the post's live list and owned list *)
  assert (CH : map (oblk RMSp.gaddr) [((RMSA.bA A, A), 7176)] = [(A, 7176)]) by reflexivity.
  assert (NDL' : List.NoDup (RI.rt_live RT Σ')).
  { apply DXJ.nodup_of_fst. intros l1 p n l2 E. exact (@ZAK.xf_live_nodup RT AXF Σ' m' l1 p n l2 ART' E). }
  rewrite ELV in NDL'.
  assert (INCL' : incl (map (oblk RMSp.gaddr) ON ++ rcX_live c) (RI.rt_live RT Σ')).
  { unfold ON. rewrite map_app, CH, ELV. change ((A, 7176) :: RI.rt_live RT Σ) with ([(A, 7176)] ++ RI.rt_live RT Σ).
    apply DXJ.incl_ins. exact INCL. }
  assert (ND' : List.NoDup (map (oblk RMSp.gaddr) ON ++ rcX_live c)).
  { unfold ON. rewrite map_app, CH. apply (DXJ.nodup_ins _ _ _ (RI.rt_live RT Σ)); [exact NDL'| exact ND| exact INCL]. }
  assert (APO' : Forall apart_shA (fp_of RMSp.gaddr ON)).
  { unfold ON. rewrite DXJ.fp_of_app. apply Forall_app. split; [exact APO|].
    constructor; [| constructor].
    assert (HA : In (A, 7176) (RI.rt_live RT Σ')) by (rewrite ELV; left; reflexivity).
    destruct (ART_live_place Σ' m' A 7176 ART' HA) as (_ & _ & HAp). exact HAp. }
  assert (SL : RTA_SEGTOP <= S) by (pose proof DXJ.seg_le_shtop as Q; destruct FFR as [(F1 & _)| F2]; lia).
  assert (LIB' : LLA.LIB_A m').
  { apply (LLA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a).
    - right; left. exact (proj1 (DCX.LIB_img _ Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [| exact I]. lia. }
  assert (ENVS' : glXP Σ' c s' m' ON sp tp lo).
  { exact (GLU.envAXS_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m' O ON sp tp lo Σ Σ'
             GLX ART' MI' STK' EFR ESP EVS INCL' ND' APO' LIB'). }
  assert (FRAME : frameAX (St := PRG.PState) c s s' m m' sp [(S, S + 112)]).
  { apply (GLU.frameAX_w5a RMSp.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m m' O sp tp lo Σ Σ'
             [(S, S + 112)] (RI.rt_live RT Σ) GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. apply INCL. apply in_or_app. right. exact Hx.
    - intros x Hx. exact Hx.
    - intros x Hx. rewrite ELV. right. exact Hx.
    - intros a HC Ho. exact (PRES a HC Ho).
    - intros a _ _ W. exact (WM a W). }
  assert (KEEP : keeps psegs (fp_of RMSp.gaddr O) m m').
  { intros xw Hx. destruct (DXJ.fp_in_A RMSp.gaddr O (bv_unsigned xw) Hx) as (q & Hq & Hr).
    assert (Hl : In (oblk RMSp.gaddr q) (RI.rt_live RT Σ)) by (apply INCL; apply in_or_app; left; apply in_map; exact Hq).
    pose proof (live_ff_apart_AF Σ m _ _ (rcX_ff c) ART0 Hl FR1) as AP.
    split; [| apply WM].
    apply (PRES xw).
    - right; right; left. exists (RMSp.gaddr (fst q)), (snd q). split; [exact Hl| lia].
    - cbn [outside]. split; [| exact I]. unfold ZI.ZS_SIZEOF, rta_ff_cls, rta_ff_size in *. lia. }
  (* the stream's 112 bytes: the public 48 and the private 64 *)
  assert (CB112 : exists j : list byte, rw_cells psegs m' S [CB 112 j]).
  { pose proof REP as (_ & jdt' & jad' & jrs' & PRIV).
    unfold RtIinitJ14B_cells.ibr_privR14, RtIinitJ14B_cells.ibr_adler14 in PRIV. revert PRIV. destruct (RtIinitJ14B_cells.ibr_wrap14 iwb =? 0); intros PRIV.
    - pose proof (proj2 (ZHK.rw_cells_app m' S _ _) (conj PUB PRIV)) as ALL.
      destruct (LTc.rw_cells_forget psegs m' _ _ ALL) as (jj & Hj). exists jj. exact Hj.
    - pose proof (proj2 (ZHK.rw_cells_app m' S _ _) (conj PUB PRIV)) as ALL.
      destruct (LTc.rw_cells_forget psegs m' _ _ ALL) as (jj & Hj). exists jj. exact Hj. }
  assert (ET0 : RMP.zc_itin zA (I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) iwb) = 0)
    by (unfold RMSA.rzc_specA; cbn [RMP.zc_itin]; unfold GR.i_tin; rewrite I3I.iW_z; reflexivity).
  assert (EO0 : RMP.zc_itout zA (I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) iwb) = 0)
    by (unfold RMSA.rzc_specA; cbn [RMP.zc_itout]; unfold GR.i_tout; rewrite I3I.iW_z; reflexivity).
  (* r2: ISR_INITA's new premises.  The raw adler cell: the K pre's S+96 word (zinit_cellsA's eighth cell, 0) carried
     to m' by ADL; at wrap 0 the model's adler is 0 (RtIinitRepA.iz_wb_adler) *)
  assert (AD0 : rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 0)]).
  { unfold RtM2ZDefsB.zinit_cellsA in ZI0.
    pose proof (proj1 (ZHK.rw_cells_app m S
      [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 52 j52; C8 (Z_to_bv 64 RtM2ZDefsB.RZA_ZALLOC);
       C8 (Z_to_bv 64 RtM2ZDefsB.RZA_ZFREE); C8 (Z_to_bv 64 0); CB 8 jdt] [C8 (Z_to_bv 64 0); CB 8 jrs]) ZI0) as (_ & Z2).
    pose proof (proj1 (ZHK.rw_cells_app m _ [C8 (Z_to_bv 64 0)] [CB 8 jrs]) Z2) as (Z3 & _). exact Z3. }
  assert (RAW : IIR.ibr_wrap iwb = 0 ->
                rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 (ZIF.zs_adler (ZAI.iz_z (ZTI.zi_init_wb iwb))))]).
  { intros W0. cbn [ZAI.iz_z ZTI.zi_init_wb]. rewrite iz_wb_adlerB.
    rewrite W0. exact (ADL W0 (Z_to_bv 64 0) AD0). }
  (* the five layout facts *)
  pose proof HOME as (FF2 & (EFF2 & _ & FFU) & _ & _ & _). subst FF2.
  assert (HA' : In (A, 7176) (RI.rt_live RT Σ')) by (rewrite ELV; left; reflexivity).
  destruct (ART_live_place Σ' m' A 7176 ART' HA') as (AL & _ & ASH).
  assert (FR1' : RI.rt_frames RT Σ' = [(rcX_ff c, 5%nat)]) by (rewrite EFR; exact FR1).
  pose proof (live_ff_apart_AF Σ' m' A 7176 (rcX_ff c) ART' HA' FR1') as AFF.
  destruct (iinit_layAX S A (rcX_ff c) SL S8 HS1 HS2 FFU FFR A0 A16 AT AL ASH AFF) as (ICH & ISO & APA & SHA & SHS).
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact FRM0|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [reflexivity|]. split; [lia|]. split.
    + intros _. split; [exact (ISR_INITA m' S A iwb junk IOK REP LEN RAW ICH ISO APA SHA SHS)|]. rewrite ET0, EO0. split; [reflexivity|]. split; [reflexivity|].
      exists no, ao, p1, p2. exact PUB.
    + exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold iinit_costAX. lia.
    + rewrite ELV. unfold ON. rewrite length_app. cbn [length]. lia.
    + rewrite <- CE1. unfold RI.rt_ceil. rewrite EVS. reflexivity.
Qed.
End IinitAXJK.
