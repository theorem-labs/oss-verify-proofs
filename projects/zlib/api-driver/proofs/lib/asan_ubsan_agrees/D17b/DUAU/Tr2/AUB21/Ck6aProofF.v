(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan deflate side, footprint form;           item 2,                  item 3): proofs of
   AUB21/Ck6aStmtF's adler32_run6aF / crc32_run6aF,        's AUB21/Ck6aProof route kept in the footprint form. The kit
   walks (AU21e/CkA's adler32_A / crc32_proofA) already conclude evtF over the caller's RNG; Ck6aProof instantiates
   RNG with the any-access footprint and drops it in RegsEqv0.evtF_eqv0. Here evtF_eqv0F keeps it: equivalent states
   (ms_eqv0) take the same step with the same accesses (RegsEqv0.step_accesses_eqv0's res_eqv0), so each step's
   accesses stay in RNG. The kit's rng facts come from the statements' (its buffer facts through kit_bufF), with the
   kit's lo at usp - FR as in Ck6aProof. *)
(* RETARGET (            , claim             , the 11-15 Both route of                   ): retarget_r5 +             find
   no image literal in this text (0 hex, decscan 0 decimal); no image value is kept. Path / name re-points only, to the r2
   vocabulary the placed ASan r2 twin                               uses: LibA.Shadow for the 11-15 AU21e.LibA.Shadow
   (l.24 below); AImg.asegs / AImg.rng_aimg for the 11-15 CkAImg.asegs / CkAImg.rng_aimg; Spec.AsanEmbed.ASHOFF for the 11-15
   AU21e.Spec.AsanEmbed.ASHOFF. Statements unchanged: adler32_run6aF_ok / crc32_run6aF_ok state the placed AU Ck6aStmtF's
   adler32_run6aF / crc32_run6aF. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Crc Require Combined.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Adler Require Combined.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require RefMemcpyLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require CkZAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAShadow. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CkAIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require AdlA_closed. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AU21e.CkA Require CrcA_z.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Shadow.   (*              re-point, path only:       LibA.Shadow for the 11-15 AU21e.LibA.Shadow, as the placed ASan r2 twin                               l.24 (             ,                  ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require Import RegsEqv0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import CkBridgeA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import CkLayerA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module NativeExec := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.
Module Shadow := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.
Module ExecF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.

(** * The run equivalence, keeping the footprint *)
Lemma mstepsF_eqv0F : forall segs RNG ms1 ms1', ExecF.mstepsF segs RNG ms1 ms1' ->
  forall ms2, ms_eqv0 ms1 ms2 -> exists ms2', ExecF.mstepsF segs RNG ms2 ms2' /\ ms_eqv0 ms1' ms2'.
Proof.
  intros segs RNG ms1 ms1' H. induction H as [x0 | x x1 x2 [Hsvc (accs & Hst & Hacc)] _ IH]; intros y E.
  - exists y. split; [constructor | exact E].
  - pose proof (step_accesses_eqv0 segs x y E) as K. rewrite Hst in K.
    destruct (RiscvSemantics.step_accesses segs y) as [b| |] eqn:Hst'; cbn [res_eqv0] in K; try contradiction.
    destruct b as [bv ba]. destruct K as [K Ka]. cbn [access_value accessed_ranges] in K, Ka.
    destruct (IH bv K) as (y2 & R & E2).
    exists y2. split; [|exact E2].
    pose proof E as (_ & _ & _ & Hsvc' & _). rewrite Hsvc in Hsvc'.
    eapply ExecF.mstepsF_cons; [| exact R].
    split; [symmetry; exact Hsvc'|]. exists ba. split; [exact Hst' | rewrite <- Ka; exact Hacc].
Qed.

Lemma evtF_eqv0F : forall segs RNG (Q : machine_state -> Prop) ms1 ms2,
  ExecF.evtF segs RNG Q ms1 -> ms_eqv0 ms1 ms2 ->
  exists ms1' ms2', Q ms1' /\ ExecF.mstepsF segs RNG ms2 ms2' /\ ms_eqv0 ms1' ms2'.
Proof.
  intros segs RNG Q ms1 ms2 (ms1' & H & HQ) E. destruct (mstepsF_eqv0F segs RNG ms1 ms1' H ms2 E) as (ms2' & R & E2).
  exists ms1', ms2'. split; [exact HQ | split; [exact R | exact E2]].
Qed.

Section FXG. Context {fx : OP.FPState}.

Notation REGS regs := (Frame.mkR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5)
  (reg_get regs 6) (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11)
  (reg_get regs 12) (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
  (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22) (reg_get regs 23)
  (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27) (reg_get regs 28) (reg_get regs 29)
  (reg_get regs 30) (reg_get regs 31)).

(** CkBridgeB2.bridge_postA in the footprint form *)
Lemma bridge_postAF : forall (FRAME : Z) (regs : bvmap 5 word) (pc : word) (m : word -> option byte) RNG (res lo : Z),
  Hoare.ret_ok (reg_get regs 1) ->
  ExecF.evtF AImg.asegs RNG
    (CkAIface.ck_postA FRAME (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
       (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
       (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
       (@OP.fp_regs fx) (@OP.fp_csr fx) res lo m)
    (MState.MS (REGS regs) (@OP.fp_regs fx) pc (@OP.fp_csr fx) None m (NativeExec.seg_rom AImg.asegs)) ->
  exists r m',
    ExecF.mstepsF AImg.asegs RNG (OP.mkst regs pc m da_rom) (OP.mkst r (reg_get regs 1) m' da_rom)
    /\ OP.getr r 10 = Z_to_bv 64 res /\ RefMemcpyLib.keeps_cs regs r
    /\ Frame.munch [(bv_unsigned (reg_get regs 2) - FRAME, bv_unsigned (reg_get regs 2))] m m'
    /\ Frame.wmono AImg.asegs m m' /\ Mem.mem_inv AImg.asegs m' /\ Frame.stk AImg.asegs m' lo (bv_unsigned (reg_get regs 2)).
Proof.
  intros FRAME regs pc m RNG res lo Hret K.
  pose proof (mkst_eqv0_MS fx regs pc m (NativeExec.seg_rom AImg.asegs)) as E0.
  destruct (evtF_eqv0F AImg.asegs _ _ _ _ K E0) as (ms1 & ms2 & Q & RUN & E1).
  unfold CkAIface.ck_postA in Q.
  destruct Q as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST).
  pose proof (eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  exists (ms_regs ms2), m'. split; [| split; [| split; [| split; [exact MU | split; [exact WM | split; [exact MI | exact ST]]]]]].
  - rewrite ret_pc_of_ret_ok in EQ by exact Hret.
    change da_rom with (NativeExec.seg_rom AImg.asegs).
    rewrite <- EQ. exact RUN.
  - rewrite getr_nz0 by reflexivity. rewrite <- (ER 10%bv eq_refl). reflexivity.
  - intros k Hk. cbn [RefMemcpyLib.callee_saved In] in Hk.
    repeat (destruct Hk as [<- | Hk];
            [ rewrite !getr_nz0 by reflexivity;
              match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity |]).
    destruct Hk.
Qed.

(** Ck6aProof.finish_frame6a in the footprint form *)
Lemma finish_frame6aF : forall (FR : Z) (regs : bvmap 5 word) (pcz : Z) (m : word -> option byte) RNG (res usp : Z)
    (ra : word),
  reg_get regs 1 = ra -> ret_ok ra -> reg_get regs 2 = zw usp ->
  HIGHMEM_LO + FR <= usp -> usp <= 2 ^ 47 -> 0 < FR <= 4096 ->
  stk_shz0 s6a_segs m usp FR ->
  ExecF.evtF AImg.asegs RNG
    (CkAIface.ck_postA FR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
       (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
       (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
       (@OP.fp_regs fx) (@OP.fp_csr fx) res (usp - FR) m)
    (MState.MS (REGS regs) (@OP.fp_regs fx) (Z_to_bv 64 pcz) (@OP.fp_csr fx) None m
       (NativeExec.seg_rom AImg.asegs)) ->
  exists regs' m',
    ExecF.mstepsF s6a_segs RNG (mkst regs (zw pcz) m s6a_rom) (mkst regs' ra m' s6a_rom)
    /\ reg_get regs' 10 = zw res /\ reg_get regs' 2 = zw usp
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
    /\ agree_out (stk_out usp FR) m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ Mem.mem_inv s6a_segs m' /\ stk_shz0 s6a_segs m' usp FR.
Proof.
  intros FR regs pcz m RNG res usp ra H1 Hret H2 Hs1 Hs2 HF SZ K. subst ra.
  destruct (bridge_postAF FR regs _ m RNG res (usp - FR) Hret K) as (r & m' & RUN & R10 & KC & MU & WM & MI & ST).
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO in Hs1'.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  rewrite SP in MU, ST.
  destruct (regs6a regs r usp res H2 R10 KC) as (E10 & E2 & CL).
  destruct (post6a m m' usp FR Hs1 Hs2 HF MU ST SZ) as (AO & GR & SZ').
  exists r, m'. split; [exact RUN|]. split; [exact E10|]. split; [exact E2|]. split; [exact CL|].
  split; [exact AO|]. split; [exact GR|]. split; [exact MI | exact SZ'].
Qed.

(** CkLayerA.kit_buf with the caller's footprint: the buffer and its shadow *)
Lemma kit_bufF : forall RNG m P (d : list byte),
  1 <= P -> P + Z.of_nat (length d) <= 2 ^ 63 ->
  OP.rdn s6a_segs m (zw P) (length d) = Some d ->
  (1 <= Z.of_nat (length d) -> shz s6a_segs m P (Z.of_nat (length d))) ->
  ExecF.rng RNG P (Z.of_nat (length d)) ->
  (1 <= Z.of_nat (length d) -> ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length d))))) ->
  CkAShadow.ck_buf RNG m P (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros RNG m P d H1 H2 Hrd Hsz HR HRs.
  pose proof (kit_buf m P d H1 H2 Hrd Hsz) as (B1 & B2 & B3 & _ & _).
  pose proof (length_map (fun b : byte => bv_unsigned b) d) as LM.
  unfold CkAShadow.ck_buf. split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. rewrite LM. split; [exact HR|].
  intros Hlt. specialize (HRs ltac:(lia)). unfold shadow_of, nshz, SHB in HRs.
  rewrite !Z.shiftr_div_pow2 in HRs by lia. rewrite Z2Nat.id in HRs by (Z.div_mod_to_equations; lia).
  change (2 ^ 3) with 8 in HRs.
  eapply ExecF.rng_sub; [exact HRs | |]; rewrite !Shadow.shad_div;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia.
Qed.

(** * The two contracts *)
Theorem adler32_run6aF_ok : adler32_run6aF.
Proof.
  unfold adler32_run6aF.
  intros RNG mem regs adler P d usp ra Hrd Ha Hcan HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB SZ0 SZB Hret H1 H2 H10 H11 H12
         FI FK FB FBs.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, ADLER_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold ADLER_FR6A in Hbuf'.
  pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'. unfold ADLER_FR6A in FK.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 176) 176 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 176 + 176) with usp in ST by lia.
  pose proof (kit_bufF RNG mem P d HP ltac:(lia) Hrd SZB FB FBs) as CB.
  pose proof (Contracts.Adler.Combined.adler32_A RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 176) adler P (Z.of_nat (length d))
                (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_ADLER32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB H10 Ha H11 HP ltac:(rewrite LB, SP; lia) H12 ltac:(lia)
                ltac:(rewrite LB; apply Z.mod_small; lia) CB) as K.
  unfold AImg.rng_aimg in K.
  specialize (K FI ltac:(rewrite SP; replace (usp - (usp - 176)) with 176 by lia; exact FK)).
  destruct (finish_frame6aF 176 regs AddrAU.f_adler32 mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal.
  rewrite (CkZAgree.adler32_z_agree adler _ (adler_ok_of_canon adler Hcan) (bZ_bytes d)).
  symmetry. apply adler32_z_spec_canon; [exact Hcan | lia].
Qed.

Theorem crc32_run6aF_ok : crc32_run6aF.
Proof.
  unfold crc32_run6aF.
  intros RNG mem regs crc P d usp ra Hrd Hc HP Hl32 Hs1 Hs2 Hmap HAM Hbuf MI SB TB SZ0 SZB Hret H1 H2 H10 H11 H12
         FI FIS FK FB FBs.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, CRC_FR6A in Hs1'. pose proof Hbuf as Hbuf'. unfold CRC_FR6A in Hbuf'.
  pose proof HAM as HAM'. unfold amem_rng, SHB, HIGHMEM_LO in HAM'. unfold CRC_FR6A in FK.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  assert (LB : length (map (fun b : byte => bv_unsigned b) d) = length d) by apply length_map.
  destruct (rt_of_shbase mem SB) as [GOT SHB].
  pose proof (stk_of_mapped mem (usp - 144) 144 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 144 + 144) with usp in ST by lia.
  pose proof (kit_bufF RNG mem P d HP ltac:(lia) Hrd SZB FB FBs) as CB.
  pose proof (Contracts.Crc.Combined.crc32_A RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 144) crc P (Z.of_nat (length d))
                (map (fun b : byte => bv_unsigned b) d)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_CRC32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) GOT SHB (ck_sh_of_tabs mem TB) H10 Hc H11 HP ltac:(rewrite LB, SP; lia)
                H12 ltac:(lia) ltac:(rewrite LB; apply Z.mod_small; lia) CB) as K.
  unfold AImg.rng_aimg, CkAShadow.rng_aimg_sh in K.
  specialize (K FI FIS ltac:(rewrite SP; replace (usp - (usp - 144)) with 144 by lia; exact FK)).
  destruct (finish_frame6aF 144 regs AddrAU.f_crc32 mem _ _ usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [|exact REST].
  rewrite E10. f_equal. rewrite (CkZAgree.crc32_z_agree P crc _ (bZ_bytes d)). reflexivity.
Qed.

End FXG.
