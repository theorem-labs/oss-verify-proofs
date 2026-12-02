(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require D_clx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsBW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessHeadP HarnessTplP HarnessDefsP HarnessPreP HarnessWI HarnessBridgeW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section PreW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.

Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation hworldA_cl := (hworldA_cl addr env frame client cl_live cl_frames cl_push RT).

(** mkstemp's stack bound ([MK_STK] at the instance). *)
Variable mk_stk : Z.

(** The runtime calls of the head (HarnessHeadP / HarnessTplP's hypotheses), and the laws. *)
Hypothesis SM2 : stack_malloc_contract RT 2.
Hypothesis MCP : memcpy_icontract RT e_asan_memcpy.
Hypothesis AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at bsegs m f (fs_size k - 8) /\ wr_at bsegs m (shad f) (fs_size k / 8).
Hypothesis ACCT : forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc bsegs m HW_TPL 12.
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

(** The calls, mkstemp (word form: GzAH/HarnessBridgeW's [mkstemp_stmtMW]) and close, and the laws their
    posts need. *)
Hypothesis MKSTEMPW : mkstemp_stmtMW gops addr env frame client cl_live cl_frames RT nstep mk_stk.
Hypothesis CLOSE : close_stmtA gops addr env frame cl_live cl_frames RT nstep.
Hypothesis NB_CC : forall fd s mo, wnobits nstep (c_close gops fd s) mo.
Hypothesis MKSTK : 0 <= mk_stk <= 0x3f0d4.
Hypothesis LFD : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CLSP : law_client_sp client.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.
(** The stack guard's cell is client memory (an image static, as errno's: HarnessDefsP's cl_push law 9), so a gz
    call's frame keeps it outside its footprint; gzopen's musl open reads it after close. *)
Hypothesis L_ssp : forall c s sp, client c s sp D_iface.SSP_GUARD 8.

(** HarnessPreP's [pro_headA] in word form: mkstemp and close, then the rest [K] from close's return, at
    [hworldA_cl]. *)
Lemma pro_headW : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop)
    (cf : config) (d : list Z) (Data : Z) (B : Type) (K KF : @M St B) (Q : B -> St -> config -> Prop),
  envA Σ c s m [] sp tp lo ->
  lo + FUZZ_STACK_GZ <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  ra = wz harness_ret_A -> a0 = wz Data -> a1 = wz (zlen d) ->
  bytes_at bsegs m Data (gz_bytes d) -> Forall (fun x => 0 <= x < 256) d -> client c s sp Data (zlen d) ->
  0 < Data -> Data + zlen d <= lo -> zlen d < 2 ^ 26 ->
  (0 < zlen d -> exists p n, In (p, n) (cl_live c) /\ p <= Data /\ Data + zlen d <= p + n) ->
  (exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v]) -> (exists g, ro_cells bsegs m D_iface.SSP_GUARD [C8 g]) ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + FUZZ_FK_GZ <= FRAMES_MAX)%nat -> FUZZ_CR_GZ <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + FUZZ_LIVE_GZ <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc harness_entry_A m)) cf ->
  (forall (sp1 f : Z) (s' : St) (m' : mem) (Σ' : rts RT)
          (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
          (cf' : config),
     hworldA_cl c s m Σ lo (bv_unsigned sp) tp (rsav_ofP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp1 f (C8 (wz f))
       s' m' Σ' Data d ->
     (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g]) ->
     frm0 fc' ->
     (* the both image's registers at close's return: s2 the fake frame's shadow, s3 and s6 the fake frame, s4 the
        input, s5 its size, s7 the name, s8 the use-after-scope byte; f is also in the frame's cell at sp1 + 48 *)
     ASTA RT Σ' (fun _ => True)
       (eq (MS (mkR (wz HW_RA_CL) (wz sp1) gp tp t0' t1' t2' (wz (bv_unsigned sp)) (wz sp1) a0' a1' a2' a3' a4' a5' a6'
                    a7' (wz f) (wz (f ≫ 3 + 2147450880)) (wz Data) (wz (zlen d)) (wz f) (wz (f + 32)) (wz (-8)) s9 s10
                    s11 t3' t4' t5' t6')
               F' (ret_pc (wz HW_RA_CL)) fc' None m' (seg_rom bsegs))) cf' ->
     ImplMAW.implMAW bsegs nstep obsF K s' Q cf') ->
  (forall (sp1 f : Z) (j48 : list byte) (s' : St) (m' : mem) (Σ' : rts RT)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
          (cf' : config),
     hworldA_cl c s m Σ lo (bv_unsigned sp) tp (rsav_ofP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp1 f (CB 8 j48)
       s' m' Σ' Data d ->
     (exists g, ro_cells bsegs m' D_iface.SSP_GUARD [C8 g]) ->
     frm0 fc' ->
     (* a refused mkstemp: the store at sp1 + 48 did not run (junk there), 0 in s10 (the result register) *)
     ASTA RT Σ' (fun _ => True)
       (eq (MS (mkR (wz HW_RA_MK) (wz sp1) gp tp t0' t1' t2' (wz (bv_unsigned sp)) (wz sp1) (wz (-1)) a1' a2' a3' a4'
                    a5' a6' a7' (wz f) (wz (f ≫ 3 + 2147450880)) (wz Data) (wz (zlen d)) (wz f) (wz (f + 32)) (wz (-8))
                    s9 (wz 0) s11 t3' t4' t5' t6')
               F' (wz HW_EPI_T) fc' None m' (seg_rom bsegs))) cf' ->
     ImplMAW.implMAW bsegs nstep obsF KF s' Q cf') ->
  ImplMAW.implMAW bsegs nstep obsF
    (gbind gops (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
       (fun rfd => match rfd with inl fd => gbind gops (c_close gops fd) (fun _ => K) | inr _ => KF end)) s Q cf.
Proof.
  intros until Q. intros ENV LOU A16 FRM Era Ea0 Ea1 DATA DRNG CLI DPOS DLO DLEN INC (ve & ENO0) (gg & SSP0) FDO MST ART0 COK CEIL0
    BFK BCR BLV HA HK HKF.
  set (usp := bv_unsigned sp) in *.
  assert (Esp : sp = wz usp) by (unfold usp; symmetry; apply wa_unsigned_id).
  pose proof COK as (STK0 & LOW & LRT & UTOP & U16).
  subst ra a0 a1.
  rewrite Esp in ENV, CLI, HA.
  replace harness_entry_A with HW_ENTRY in HA by reflexivity.
  pose proof Hlaws as (L_mi & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof Hpush as (P_live & P_frames & _ & _ & P_frout & P_clin & P_own & P_keep & P_err).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  pose proof (af_sp0_win RT AF Σ m ART0) as SPW.
  assert (LOB : 0x7fff7f800000 <= lo) by (unfold STACK_WIN in LOW; lia).
  assert (UT' : usp + 16 <= 0x800000000000) by exact UTOP.
  assert (LOU' : lo + 0x40000 <= usp) by exact LOU.
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  eapply (implMAW_rt RT nstep Hnobs _ s Q _ PMc (cfg_model cf) cf (asta_pin RT Σ PMc _ cf HA)).
  2: { split; reflexivity. }
  eapply cps_seq.
  { exact (pre_mkA addr env frame client cl_live cl_frames cl_push RT AF SM2 MCP AFW ACCT Hlaws HlawA
             Hpush usp (wz harness_ret_A) gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
             t5 t6 F fc m c s lo Σ (pin PMc (cfg_model cf)) Data (zlen d) ENV STK0 LOW LOU UTOP U16
             (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST) ART0 BFK BCR). }
  apply cps_of_each. intros c4 (Σ1 & sp1 & f & m4 & w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6
                               & F4 & HA4 & EN4 & FR04 & FRS1 & LV1 & SP1 & VSH1 & CRD1 & ART4 & MI4 & STK4 & HSP & S32 & F0
                               & F64
                               & FLO & FHI & (ja & jc & jd & jb & FR4) & SAV4 & HDR4 & TPL4 & SHF4 & AG04 & NFA).
  apply cps_conseq with (P := eq c4) (Q := eq c4); [apply cps_refl | intros c0 E; exact E |]. intros c' <-.
  eexists Σ1, _. split; [exact HA4|].
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (EUS : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (A16s : sp1 mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (FLO' : f + 256 <= lo) by (unfold STACK_WIN in *; lia).
  assert (INF1 : In (f, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  assert (INFc : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P_frames; left; reflexivity).
  (* the both image stores the fake frame's address at sp1 + 48 between mkstemp's return and close's call: that
     cell apart, in the frame's first 64 bytes (junk until then) *)
  apply (rw_cells_split_CB bsegs _ _ [] 64 ja
           [C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd; C8 (wz f); C8 (wz 0);
            CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb] [48; 8; 8]%nat) in FR4; [| reflexivity].
  cbn [mk_CB_cells app] in FR4.
  lazymatch type of FR4 with rw_cells _ _ _ (CB 48 ?a1 :: CB 8 ?a2 :: CB 8 ?a3 :: _) =>
    remember a1 as ja1 eqn:Eja1; remember a2 as j48 eqn:Ej48; remember a3 as ja3 eqn:Eja3 end.
  clear Eja1 Ej48 Eja3.
  (* errno lies in the image's statics: apart from the stack, the fake frame and its shadow, and the input's chunk *)
  pose proof (af_frames_align RT AF Σ1 m4 f 2%nat ART4 INF1) as (_ & SGf).
  pose proof errno_below as EB. pose proof errno_above as EA.
  assert (DERR : forall x, Data <= x < Data + zlen d -> outside ERRNO_IV x).
  { intros x Hx. destruct (INC ltac:(lia)) as (p & n & IN & P1 & P2).
    pose proof ENV as (_ & _ & _ & ICL & _).
    destruct (af_live_range RT AF Σ m p n ART0 (ICL _ IN)) as (_ & _ & [LR | LR]); apply errno_out;
      [left | right]; unfold SEGTOP_A in *; lia. }
  (* errno's cell, client memory at the entry, which the head keeps *)
  assert (SSP4 : ro_cells bsegs m4 D_iface.SSP_GUARD [C8 gg]).
  { apply (ro_cells_agree bsegs m m4 _ _ SSP0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AG04. right; left. apply D_clx.client_static_intro. unfold D_iface.SSP_GUARD in Hx. lia. }
  assert (ENO4 : rw_cells bsegs m4 D_defs.ERRNO_A [C4 ve]).
  { apply (rw_cells_agree_nw bsegs m m4 _ _ ENO0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AG04. pose proof (LAWC Σ c s m [] (wz usp) tp lo D_defs.ERRNO_A 4 (bv_unsigned x) ENV
                                        (P_err c s (wz usp)) ltac:(lia)) as AC.
    rewrite EUU in AC. exact AC. }
  (* mkstemp(f + 32) *)
  rewrite GBIND.
  eapply (implMAW_callAW RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact (MKSTEMPW (f + 32) f 2%nat).
  - exact EN4.
  - split; [reflexivity|]. split.
    { apply (L_csub _ s (wz sp1) f (fs_size 2 - 8)); [exact (P_own c f 2%nat s (wz sp1)) | lia | lia |].
      change (fs_size 2) with 256. lia. }
    split; [exact INFc|]. split; [lia|]. split; [change (fs_size 2) with 256; lia|].
    split; [Z.div_mod_to_equations; lia|].
    split; [exact TPL4|].
    split; [exists ve; exact ENO4 | exists gg; exact SSP4].
  - constructor; [| constructor]. intros _. split; [exact (hwp_sh_tpl m4 f F64 ltac:(lia) SHF4)|].
    right; left. exists f, 2%nat. split; [exact INF1 | change (fs_size 2) with 256; lia].
  - rewrite EUS. lia.
  - rewrite EUS. exact A16s.
  - exact FRM.
  - exact (pin_fdfs_only PMc (cfg_model cf) FDO).
  - exact (pin_mat_stable PMc (cfg_model cf) MST).
  - exact ART4.
  - split; [rewrite EUS; exact STK4|]. split; [rewrite SP1; exact LOW|]. split; [rewrite EUS; unfold RT_STACK; lia|].
    split; [rewrite EUS; unfold USTACK_TOP; lia|]. rewrite EUS. exact A16s.
  - (* kit (e2): the ceiling, kept by the head (rt_vsh) and above the entry's sp *)
    rewrite EUS, (rt_ceil_vsh RT _ _ VSH1). lia.
  - rewrite FRS1. cbn [length]. unfold FUZZ_FK_GZ in BFK. lia.
  - assert (E34 : FUZZ_CR_GZ = 17179869184) by reflexivity. lia.
  - rewrite LV1. unfold FUZZ_LIVE_GZ in BLV. lia.
  - exact HA4.
  - intros r st2 cf2 (Σ2 & HA2 & FRS2 & CR2 & SP02 & VS2 & LV2 & _).
    destruct (ASTA_unpack RT Σ2 _ _ cf2 HA2) as (ms2 & (POST2 & RA2) & HA2'). clear HA2.
    destruct POST2 as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & F5 & fc5
                       & m5 & -> & FRM5 & EN5 & FR5 & _ & (A0b & FDR & NAME5 & (v5 & ENO5))).
    cbn [ms_mem] in RA2. destruct RA2 as (ART5 & MI5 & STK5). rewrite EUS in STK5.
    cbv beta in EN5.
    (* the frame since the entry, at c: mkstemp's template (in the fake frame) drops, errno stays *)
    assert (FRu2 : frame c s st2 m4 m5 (wz usp) ERRNO_IV).
    { pose proof (P_frout c (f, 2%nat) s st2 m4 m5 _ _ FR5) as F5c.
      assert (F5u : frame c s st2 m4 m5 (wz usp) ((f + 32, f + 32 + 12) :: ERRNO_IV)).
      { apply (L_mono c s st2 m4 m5 (wz usp) (wz sp1) _ _ F5c); [rewrite EUU, EUS; lia | intros x Hx; exact Hx]. }
      apply (LFD c s st2 m4 m5 (wz usp) _ ERRNO_IV Σ s m [] (wz usp) tp lo F5u ENV).
      intros iv x [<- | Hin] Hx HO.
      - cbn [fst snd] in Hx. split; [unfold USTACK_TOP; lia|].
        rewrite EUU. intros Hc. apply (NFA x); [left; lia|].
        apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hc | intros e' He; exact He
          | intros e' He; exact He | lia].
      - exfalso. unfold ERRNO_IV in Hin, HO. destruct Hin as [<- | []]. cbn [fst snd outside] in Hx, HO.
        destruct HO as [HO _]. exact (HO Hx). }
    assert (AB5 : forall x : word, sp1 <= bv_unsigned x -> m5 x = m4 x).
    { intros x Hx. apply (L_above _ s st2 m4 m5 (wz sp1) _ x FR5); [rewrite EUS; lia|].
      cbn [outside]. split; [lia | apply errno_out; right; unfold SEGTOP_A in *; lia]. }
    assert (FK5 : forall x : word, f <= bv_unsigned x < f + 248 -> ~ (f + 32 <= bv_unsigned x < f + 44) ->
                    m5 x = m4 x).
    { intros x Hx Hn. apply (P_keep _ s st2 m4 m5 (wz sp1) _ f 2%nat x FR5 INFc ltac:(lia)); [left; change (fs_size 2) with 256; lia|].
      cbn [outside]. split; [lia | apply errno_out; right; lia]. }
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHR : shad (f + fs_size 2) = f / 8 + 2147450880 + 32).
    { change (fs_size 2) with 256. rewrite (shad_add f 256) by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (SH5 : forall x : word, f / 8 + 2147450880 <= bv_unsigned x < f / 8 + 2147450880 + 32 -> m5 x = m4 x).
    { intros x Hx. apply (P_keep _ s st2 m4 m5 (wz sp1) _ f 2%nat x FR5 INFc ltac:(lia)).
      - right. rewrite SHR. unfold shad, SHB. lia.
      - cbn [outside]. split; [destruct FHI as [FH | FH]; Z.div_mod_to_equations; lia|].
        apply errno_out. right. unfold SEGTOP_A in *. Z.div_mod_to_equations. lia. }
    (* the input, the caller's own memory: kept by mkstemp *)
    assert (CL1 : client (cl_push c (f, 2%nat)) s (wz sp1) Data (zlen d)).
    { apply P_clin. apply (CLSP c s (wz usp) (wz sp1) Data (zlen d) CLI). rewrite EUU, EUS. lia. }
    (* the frame's cells at m5: mkstemp keeps the stack above sp1 *)
    assert (FR5m : ltac:(lazymatch type of FR4 with rw_cells _ _ _ ?L => exact (rw_cells bsegs m5 sp1 L) end)).
    { apply (rw_cells_agree_nw bsegs m4 m5 _ _ FR4). intros x Hx. rewrite AB5; [reflexivity | lia]. }
    assert (SAV5m : rw_cells bsegs m5 (usp + -104) (hw_saved (wz harness_ret_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
    { apply (rw_cells_agree_nw bsegs m4 m5 _ _ SAV4). intros x Hx. unfold hw_saved in Hx.
      cbn [cells_size csize Nat.add] in Hx. rewrite AB5; [reflexivity | lia]. }
    (* the input is client memory at the entry, the fake frame is not: they are apart *)
    assert (DFR : forall x, Data <= x < Data + zlen d -> ~ (f <= x < f + 256)).
    { intros x Hx Hf. pose proof (LAWC Σ c s m [] (wz usp) tp lo Data (zlen d) x ENV CLI Hx) as AC.
      rewrite EUU in AC. apply (NFA x); [left; exact Hf|].
      apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact AC | intros e' He; exact He
        | intros e' He; exact He | lia]. }
    assert (KD5 : forall x : word, Data <= bv_unsigned x < Data + zlen d -> m5 x = m4 x).
    { intros x Hx. apply (L_ckeep _ s st2 m4 m5 (wz sp1) _ Data (zlen d) x FR5 CL1 Hx).
      cbn [outside]. split; [pose proof (DFR (bv_unsigned x) Hx); lia | exact (DERR _ Hx)]. }
    pose proof (L_cfr _ s st2 m4 m5 (wz sp1) _ Data (zlen d) FR5 CL1) as CL2.
    assert (KD4 : forall x : word, Data <= bv_unsigned x < Data + zlen d -> m4 x = m x).
    { intros x Hx. apply AG04. pose proof (LAWC Σ c s m [] (wz usp) tp lo Data (zlen d) (bv_unsigned x) ENV CLI Hx) as AC.
      rewrite EUU in AC. exact AC. }
    destruct r as [fd | e]; cbv beta iota; cbn iota in A0b, FDR.
    2: {
      (* a refused mkstemp (harness patch 05): `bgez a0` falls through, the early return into the epilogue's tail *)
      assert (A0w : a0b = wz (-1)) by (rewrite A0b; apply gzw_wz).
      eapply (implMAW_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2));
        [exact mat_stable_true | exact (asta_pin RT Σ2 _ _ cf2 HA2') | |].
      { intros ms <-.
        replace (ret_pc (wz HW_RA_MK)) with (wz HW_RA_MK) by (symmetry; apply ret_pc_even; unfold HW_RA_MK; lia).
        rewrite A0w. apply hwp_mkfail. }
      intros c3 Hc3. destruct (asta_unpin RT Σ2 _ _ _ c3 Hc3) as [Hc3' _].
      pose proof (L_trans c s s st2 m m4 m5 (wz usp) ERRNO_IV
                    (L_mono c s s m m4 (wz usp) (wz usp) [] ERRNO_IV FR04 (Z.le_refl _) (fun _ _ => I)) FRu2) as FR'.
      assert (CELLS5 : hcellsP_cl m5 usp sp1 f (CB 8 j48)
                         (rsav_ofP (wz harness_ret_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
      { pose proof (AFW Σ2 m5 f 2 ART5 ltac:(rewrite FRS2; exact INF1)) as (WF5 & _). change (fs_size 2 - 8) with 248 in WF5.
        split; [exists ja1, ja3, jc, jd, jb; exact FR5m|].
        split; [reflexivity|].
        split; [exact SAV5m|].
        split; [reflexivity|].
        split; [apply (rw_cells_agree_nw bsegs m4 m5 _ _ HDR4); intros x Hx; unfold hw_hd in Hx; cbn [cells_size csize Nat.add] in Hx;
                rewrite FK5; [reflexivity | lia | lia]|].
        split.
        { assert (W12 : wr_at bsegs m5 (f + 32) 12) by (apply (wr_at_sub m5 f 248 (f + 32) 12 WF5); lia).
          split; [split; [split; [reflexivity | exact I] | cbn [cells_bytes cbytes]; rewrite app_nil_r; exact NAME5]|].
          exact W12. }
        split; [apply (rw_cells_agree_nw bsegs m4 m5 _ _ SHF4); intros x Hx; unfold hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
                rewrite E3 in Hx; rewrite SH5; [reflexivity | lia]|].
        destruct (wr_at_rw_CB m5 (f + 64) 20 ltac:(apply (wr_at_sub m5 f 248 (f + 64) 20 WF5); lia) ltac:(lia)) as (jw & JW).
        destruct (wr_at_rw_CB m5 (f + 128) 4 ltac:(apply (wr_at_sub m5 f 248 (f + 128) 4 WF5); lia) ltac:(lia)) as (je & JE).
        split; [exists jw; exact JW|].
        split; [exists je; exact JE | exists v5; exact ENO5]. }
      assert (SSP5 : ro_cells bsegs m5 D_iface.SSP_GUARD [C8 gg]).
      { apply (ro_cells_agree bsegs m4 m5 _ _ SSP4). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        assert (OX : outside ERRNO_IV (bv_unsigned x))
          by (apply errno_out; unfold D_iface.SSP_GUARD, D_defs.ERRNO_A, D_defs.TP_A in *; lia).
        apply (L_ckeep _ s st2 m4 m5 (wz sp1) _ D_iface.SSP_GUARD 8 x FR5 (L_ssp _ s (wz sp1)) ltac:(lia)).
        cbn [outside]. split; [unfold D_iface.SSP_GUARD, SEGTOP_A in *; lia | exact OX]. }
      apply (HKF sp1 f j48 st2 m5 Σ2 t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b F5 fc5 c3);
        [| exists gg; exact SSP5 | exact FRM5 | exact Hc3'].
      refine (conj ENV (conj ART0 (conj FR' (conj EN5 (conj CELLS5 (conj _ (conj DRNG (conj _ (conj CL2 (conj DPOS
        (conj DLO (conj DLEN (conj HSP (conj S32 (conj U16 (conj LOU (conj UTOP (conj F0 (conj F64 (conj FLO (conj FHI
        (conj ART5 (conj MI5 (conj STK5 (conj _ (conj _ (conj _ (conj _ (conj LOW (conj BFK (conj BCR (conj BLV
        (conj INC (conj NFA (conj (eq_trans VS2 VSH1) CEIL0))))))))))))))))))))))))))))))))))).
      * apply (bytes_at_agree bsegs m m5 _ _ DATA). intros x Hx. unfold gz_bytes, zlen in *. rewrite length_map in Hx.
        rewrite KD5, KD4; [reflexivity | unfold zlen; lia | unfold zlen; lia].
      * intros Z1. destruct (INC Z1) as (p & n & IN & P1 & P2).
        pose proof EN5 as (_ & _ & _ & ICL & _). assert (IN' : In (p, n) (rt_live RT Σ2)) by (apply ICL; rewrite P_live; exact IN).
        destruct (af_acc_live RT AF Σ2 m5 p n ART5 IN') as [_ ACC]. exact (acc_sub bsegs m5 p n Data (zlen d) ACC P1 P2).
      * rewrite FRS2. exact FRS1.
      * rewrite SP02. exact SP1.
      * unfold HARNESS_FRAME_CR. lia.
      * rewrite LV1 in LV2. lia. }
    (* a created file: `bgez a0` is taken, then close(fd) *)
    assert (A0w : a0b = wz fd) by (rewrite A0b; apply gzw_wz).
    (* THE BOTH IMAGE: before close's call the fake frame's address is stored at sp1 + 48 ([hwp_mkret]) *)
    assert (C48 : rw_cells bsegs m5 (sp1 + 48) [CB 8 j48]).
    { pose proof FR5m as X.
      lazymatch type of X with rw_cells _ _ _ (?c1 :: ?c2 :: ?rest) =>
        change (c1 :: c2 :: rest) with ([c1] ++ [c2] ++ rest) in X end.
      apply rw_cells_app in X as (_ & X). cbn [cells_size csize Nat.add] in X.
      apply rw_cells_app in X as (X & _). replace (sp1 + Z.of_nat 48) with (sp1 + 48) in X by lia. exact X. }
    (* close(fd) *)
    eapply (implMAW_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2));
      [exact mat_stable_true | exact (asta_pin RT Σ2 _ _ cf2 HA2') | |].
    { intros ms <-.
      replace (ret_pc (wz HW_RA_MK)) with (wz HW_RA_MK) by (symmetry; apply ret_pc_even; unfold HW_RA_MK; lia).
      rewrite A0w. eapply hwp_mkret; [lia | exact S32 | lia | lia | lia | exact C48 | exact MI5]. }
    intros c3 Hc3. cbv beta. rewrite GBIND.
    destruct (ASTA_unpack RT Σ2 _ _ c3 Hc3) as (ms3 & (m5b & -> & MU5b & WM5b & MI5b & C48b) & Hc3'). clear Hc3.
    (* what the store keeps: everything but the cell *)
    assert (K5b : forall x : word, ~ (sp1 + 48 <= bv_unsigned x < sp1 + 56) -> m5b x = m5 x).
    { intros x Hx. apply MU5b. cbn [outside]. split; [exact Hx | exact I]. }
    assert (STKu5 : stk bsegs m5 sp1 usp).
    { assert (K1 : stk bsegs m5 sp1 (usp + -104)).
      { pose proof (stk_of_rw_cells bsegs m5 _ _ FR5m) as KS. eapply hwa_stk_eq; [exact KS|].
        cbn [cells_size csize]. rewrite Nat.add_0_r, !Nat2Z.inj_add, Z2Nat.id by lia. lia. }
      assert (K2 : stk bsegs m5 (usp + -104) usp).
      { pose proof (stk_of_rw_cells bsegs m5 _ _ SAV5m) as KS. eapply hwa_stk_eq; [exact KS|].
        unfold hw_saved. cbn [cells_size csize Nat.add]. lia. }
      exact (stk_merge bsegs m5 _ (usp + -104) _ K1 K2 ltac:(lia)). }
    pose proof Hlaws as (_ & _ & _ & _ & _ & L_push & L_pop & _).
    pose proof Hpush as (_ & _ & P_envin & P_envout & _).
    pose proof EN5 as (ENVp & TP5 & OWN5 & ICL5 & IFR5 & LEN5).
    assert (ENu : env c st2 m5 [] (wz usp) tp lo).
    { apply (L_pop c st2 m5 [] (wz usp) (wz sp1) tp lo s m [] (P_envout c (f, 2%nat) st2 m5 [] (wz sp1) tp lo ENVp)
               (proj1 ENV)); rewrite ?EUS, ?EUU; [lia | exact STKu5]. }
    assert (EAu : envA Σ2 c st2 m5 [] (wz usp) tp lo).
    { refine (conj ENu (conj TP5 (conj (Forall_nil _) (conj _ (conj _ _))))).
      - rewrite P_live in ICL5. exact ICL5.
      - intros e He. apply IFR5. rewrite P_frames. right. exact He.
      - rewrite P_live in LEN5. exact LEN5. }
    assert (ACL0 : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x ART0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (STK5ub : stk bsegs m5b lo usp).
    { apply (stk_wmono' m5 m5b lo usp); [| exact WM5b]. exact (stk_merge bsegs m5 _ sp1 _ STK5 STKu5 ltac:(lia)). }
    assert (ENVkb : env c st2 m5b [] (wz usp) tp lo /\ frame c st2 st2 m5 m5b (wz usp) []).
    { apply (HlawA Σ Σ2 c s m [] (wz usp) tp lo st2 m5 m5b [] (wz usp) ENV ART0 ltac:(lia) EAu ART5);
        [| exact WM5b | exact MI5b |].
      - intros a H0 _ _. rewrite EUU in H0. apply K5b. destruct (ACL0 _ H0); lia.
      - rewrite EUU. exact STK5ub. }
    destruct ENVkb as (ENub & FRub).
    pose proof (L_push c st2 m5b m5b [] (wz usp) (wz sp1) tp lo ENub) as E5s.
    rewrite EUS, EUU in E5s.
    specialize (E5s ltac:(lia) (munch_refl _ m5b) (wmono_refl bsegs m5b) MI5b).
    assert (ENpb : env (cl_push c (f, 2%nat)) st2 m5b [] (wz sp1) tp lo).
    { apply (P_envin c (f, 2%nat) st2 m5b [] (wz sp1) tp lo E5s); [cbn [fst snd]; change (fs_size 2) with 256; lia| |].
      - constructor.
      - exact SGf. }
    assert (EN5b : envA Σ2 (cl_push c (f, 2%nat)) st2 m5b [] (wz sp1) tp lo)
      by exact (conj ENpb (conj TP5 (conj OWN5 (conj ICL5 (conj IFR5 LEN5))))).
    assert (ART5b : ART RT Σ2 m5b).
    { apply (ART_of_munch RT AF Σ2 m5 m5b _ lo ART5 ltac:(rewrite SP02, SP1; exact LOW) MU5b WM5b).
      apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia| apply wclient_nil]. }
    assert (STK5b : stk bsegs m5b lo sp1) by exact (stk_wmono' m5 m5b lo sp1 STK5 WM5b).
    assert (ENO5b : rw_cells bsegs m5b D_defs.ERRNO_A [C4 v5]).
    { apply (rw_cells_agree_nw bsegs m5 m5b _ _ ENO5). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      apply K5b. unfold SEGTOP_A in *. lia. }
    assert (FRu5b : frame c st2 st2 m5 m5b (wz usp) ERRNO_IV)
      by exact (L_mono c st2 st2 m5 m5b (wz usp) (wz usp) [] ERRNO_IV FRub (Z.le_refl _) (fun _ _ => I)).
    (* the frame's cells at m5b: the first 48 bytes, the cell written, the rest *)
    assert (FR5b : rw_cells bsegs m5b sp1
                     [CB 48 ja1; C8 (wz f); CB 8 ja3; C8 (wz (f + 32)); CB 8 jc; C8 (wz SHB); CB 32 jd; C8 (wz f);
                      C8 (wz 0); CB (Z.to_nat (usp + -104 - (sp1 + 136))) jb]).
    { pose proof FR5m as X.
      lazymatch type of X with rw_cells _ _ _ (?c1 :: ?c2 :: ?rest) =>
        change (c1 :: c2 :: rest) with ([c1] ++ [c2] ++ rest) in X;
        apply rw_cells_app in X as (P1 & P23); cbn [cells_size csize Nat.add] in P23;
        apply rw_cells_app in P23 as (_ & P3); cbn [cells_size csize Nat.add] in P3;
        apply (proj2 (rw_cells_app m5b sp1 [c1] (C8 (wz f) :: rest)));
        split;
        [ apply (rw_cells_agree_nw bsegs m5 m5b _ _ P1); intros x Hx; apply K5b;
          cbn [cells_size csize Nat.add] in Hx; lia |];
        cbn [cells_size csize Nat.add];
        apply (proj2 (rw_cells_app m5b (sp1 + Z.of_nat 48) [C8 (wz f)] rest));
        split; [replace (sp1 + Z.of_nat 48) with (sp1 + 48) by lia; exact C48b|];
        cbn [cells_size csize Nat.add];
        apply (rw_cells_agree_nw bsegs m5 m5b _ _ P3); intros x Hx; apply K5b; lia
      end. }
    eapply (implMAW_callA0 RT nstep Hnobs env frame addr cl_live cl_frames).
    + apply CLOSE. right; exact FDR.
    + intros mo. exact (NB_CC _ _ mo).
    + exact EN5b.
    + split; [symmetry; apply gzw_wz | exists v5; exact ENO5b].
    + constructor.
    + rewrite EUS. lia.
    + rewrite EUS. exact A16s.
    + exact FRM5.
    + exact (pin_fdfs_only (fun _ => True) (cfg_model cf2) fdfs_only_true).
    + exact (pin_mat_stable (fun _ => True) (cfg_model cf2) mat_stable_true).
    + exact ART5b.
    + split; [rewrite EUS; exact STK5b|]. split; [rewrite SP02, SP1; exact LOW|].
      split; [rewrite EUS; unfold RT_STACK; lia|]. split; [rewrite EUS; unfold USTACK_TOP; lia|]. rewrite EUS. exact A16s.
    + rewrite EUS, (rt_ceil_vsh RT _ _ VS2), (rt_ceil_vsh RT _ _ VSH1). lia.
    + rewrite FRS2, FRS1. cbn [length]. unfold FUZZ_FK_GZ in BFK. lia.
    + assert (E34 : FUZZ_CR_GZ = 17179869184) by reflexivity. lia.
    + rewrite <- Nat2Z.inj_add. unfold FUZZ_LIVE_GZ in BLV. rewrite LV1 in LV2. lia.
    + exact Hc3'.
    + intros rr st3 cf3 (Σ3 & HA3 & FRS3 & CR3 & SP03 & VS3 & LV3 & _).
      destruct (ASTA_unpack RT Σ3 _ _ cf3 HA3) as (ms3 & (POST3 & RA3) & HA3'). clear HA3.
      destruct POST3 as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & F6 & fc6
                         & m6 & -> & FRM6 & EN6 & FR6 & _ & (v6 & ENO6)).
      cbn [ms_mem] in RA3. destruct RA3 as (ART6 & MI6 & STK6). rewrite EUS in STK6.
      cbv beta in EN6.
      assert (FRu3 : frame c st2 st3 m5b m6 (wz usp) ERRNO_IV).
      { apply (L_mono c st2 st3 m5b m6 (wz usp) (wz sp1) ERRNO_IV ERRNO_IV); [| rewrite EUU, EUS; lia | intros x Hx; exact Hx].
        exact (P_frout c (f, 2%nat) st2 st3 m5b m6 _ _ FR6). }
      pose proof (L_trans c s s st3 m m4 m6 (wz usp) ERRNO_IV
                    (L_mono c s s m m4 (wz usp) (wz usp) [] ERRNO_IV FR04 (Z.le_refl _) (fun _ _ => I))
                    (L_trans c s st2 st3 m4 m5 m6 (wz usp) ERRNO_IV FRu2
                       (L_trans c st2 st2 st3 m5 m5b m6 (wz usp) ERRNO_IV FRu5b FRu3))) as FR'.
      (* what the two calls keep: the stack above sp1, the fake frame, its shadow *)
      assert (AB6 : forall x : word, sp1 <= bv_unsigned x -> m6 x = m5b x).
      { intros x Hx. apply (L_above _ st2 st3 m5b m6 (wz sp1) ERRNO_IV x FR6); [rewrite EUS; lia|].
        apply errno_out; right; unfold SEGTOP_A in *; lia. }
      assert (FK6 : forall x : word, f <= bv_unsigned x < f + 248 -> m6 x = m5b x).
      { intros x Hx. apply (P_keep _ st2 st3 m5b m6 (wz sp1) ERRNO_IV f 2%nat x FR6 INFc ltac:(lia));
          [left; change (fs_size 2) with 256; lia | apply errno_out; right; lia]. }
      assert (SH6 : forall x : word, f / 8 + 2147450880 <= bv_unsigned x < f / 8 + 2147450880 + 32 -> m6 x = m5b x).
      { intros x Hx. apply (P_keep _ st2 st3 m5b m6 (wz sp1) ERRNO_IV f 2%nat x FR6 INFc ltac:(lia)).
        - right. rewrite SHR. unfold shad, SHB. lia.
        - apply errno_out. right. unfold SEGTOP_A in *. Z.div_mod_to_equations. lia. }
      assert (KD6 : forall x : word, Data <= bv_unsigned x < Data + zlen d -> m6 x = m5b x).
      { intros x Hx. exact (L_ckeep _ st2 st3 m5b m6 (wz sp1) ERRNO_IV Data (zlen d) x FR6 CL2 Hx (DERR _ Hx)). }
      pose proof (L_cfr _ st2 st3 m5b m6 (wz sp1) ERRNO_IV Data (zlen d) FR6 CL2) as CL3.
      (* the harness's cells at m6 *)
      assert (CELLS6 : hcellsP_cl m6 usp sp1 f (C8 (wz f))
                         (rsav_ofP (wz harness_ret_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
      { pose proof (AFW Σ3 m6 f 2 ART6 ltac:(rewrite FRS3, FRS2; exact INF1)) as (WF6 & _). change (fs_size 2 - 8) with 248 in WF6.
        split; [exists ja1, ja3, jc, jd, jb; apply (rw_cells_agree_nw bsegs m5b m6 _ _ FR5b); intros x Hx;
                rewrite AB6; [reflexivity | lia]|].
        split; [reflexivity|].
        split; [apply (rw_cells_agree_nw bsegs m5 m6 _ _ SAV5m); intros x Hx; unfold hw_saved in Hx; cbn [cells_size csize Nat.add] in Hx;
                rewrite AB6, K5b; [reflexivity | lia | lia]|].
        split; [reflexivity|].
        split; [apply (rw_cells_agree_nw bsegs m4 m6 _ _ HDR4); intros x Hx; unfold hw_hd in Hx; cbn [cells_size csize Nat.add] in Hx;
                rewrite FK6, K5b, FK5; [reflexivity | lia | lia | lia | lia]|].
        split.
        { assert (W12 : wr_at bsegs m6 (f + 32) 12) by (apply (wr_at_sub m6 f 248 (f + 32) 12 WF6); lia).
          assert (B12 : bytes_at bsegs m6 (f + 32) (gz_bytes (GZIO_NAME ++ [0]))).
          { apply (bytes_at_agree bsegs m5 m6 _ _ NAME5). intros x Hx. cbn in Hx.
            rewrite FK6, K5b; [reflexivity | lia | lia]. }
          split; [split; [split; [reflexivity | exact I] | cbn [cells_bytes cbytes]; rewrite app_nil_r; exact B12]|].
          exact W12. }
        split; [apply (rw_cells_agree_nw bsegs m4 m6 _ _ SHF4); intros x Hx; unfold hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
                rewrite E3 in Hx; rewrite SH6, K5b, SH5; [reflexivity | lia | Z.div_mod_to_equations; lia | lia]|].
        destruct (wr_at_rw_CB m6 (f + 64) 20 ltac:(apply (wr_at_sub m6 f 248 (f + 64) 20 WF6); lia) ltac:(lia)) as (jw & JW).
        destruct (wr_at_rw_CB m6 (f + 128) 4 ltac:(apply (wr_at_sub m6 f 248 (f + 128) 4 WF6); lia) ltac:(lia)) as (je & JE).
        split; [exists jw; exact JW|].
        split; [exists je; exact JE | exists v6; exact ENO6]. }
      assert (SSP6 : ro_cells bsegs m6 D_iface.SSP_GUARD [C8 gg]).
      { apply (ro_cells_agree bsegs m4 m6 _ _ SSP4). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
        assert (OX : outside ERRNO_IV (bv_unsigned x))
          by (apply errno_out; unfold D_iface.SSP_GUARD, D_defs.ERRNO_A, D_defs.TP_A in *; lia).
        rewrite (L_ckeep _ st2 st3 m5b m6 (wz sp1) ERRNO_IV D_iface.SSP_GUARD 8 x FR6 (L_ssp _ st2 (wz sp1))
                   ltac:(lia) OX).
        rewrite K5b; [| unfold D_iface.SSP_GUARD, SEGTOP_A in *; lia].
        apply (L_ckeep _ s st2 m4 m5 (wz sp1) _ D_iface.SSP_GUARD 8 x FR5 (L_ssp _ s (wz sp1)) ltac:(lia)).
        cbn [outside]. split; [unfold D_iface.SSP_GUARD, SEGTOP_A in *; lia | exact OX]. }
      apply (HK sp1 f st3 m6 Σ3 t0c t1c t2c a0c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c F6 fc6 cf3);
        [| exists gg; exact SSP6 | exact FRM6 | exact HA3'].
      refine (conj ENV (conj ART0 (conj FR' (conj EN6 (conj CELLS6 (conj _ (conj DRNG (conj _ (conj CL3 (conj DPOS
        (conj DLO (conj DLEN (conj HSP (conj S32 (conj U16 (conj LOU (conj UTOP (conj F0 (conj F64 (conj FLO (conj FHI
        (conj ART6 (conj MI6 (conj STK6 (conj _ (conj _ (conj _ (conj _ (conj LOW (conj BFK (conj BCR (conj BLV
        (conj INC (conj NFA (conj (eq_trans VS3 (eq_trans VS2 VSH1)) CEIL0))))))))))))))))))))))))))))))))))).
      * apply (bytes_at_agree bsegs m m6 _ _ DATA). intros x Hx. unfold gz_bytes, zlen in *. rewrite length_map in Hx.
        rewrite KD6, K5b, KD5, KD4; [reflexivity | unfold zlen; lia | unfold zlen; lia | unfold zlen; lia | unfold zlen; lia].
      * intros Z1. destruct (INC Z1) as (p & n & IN & P1 & P2).
        pose proof EN6 as (_ & _ & _ & ICL & _). assert (IN' : In (p, n) (rt_live RT Σ3)) by (apply ICL; rewrite P_live; exact IN).
        destruct (af_acc_live RT AF Σ3 m6 p n ART6 IN') as [_ ACC]. exact (acc_sub bsegs m6 p n Data (zlen d) ACC P1 P2).
      * rewrite FRS3, FRS2. exact FRS1.
      * rewrite SP03, SP02. exact SP1.
      * unfold HARNESS_FRAME_CR. lia.
      * rewrite LV1 in LV2. lia.
Qed.

End PreW.
