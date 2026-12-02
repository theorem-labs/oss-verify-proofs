(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc17b 3c9a7cd1dd45e2701e71721e81a09ae8 *)
(* reloc14 e9a3f275dce0d639122a07ac7226709c *)
(*                    (      's cut): the BOTH walk of DUA/Zd/ZdDeflEarlyA.v (template md5         ) on the both
   deflate (both listing l.99522-     , the epilogue l.102341-      ), on Both/DUA/Zd/ZdDeflZtA (       's, held for
   the OLD/NEW row                       ). What the both code does differently: the 256-byte frame and the two
   UBSan alignment checks of ZdDeflZtA's prefix; from + 0x134 on, pv / flush / the shadow address of avail_in are
   spilled to the frame (144 / 120 / 104 / 112) and read back; the reloaded state's NULL and `& 7` checks (+ 0x1bc /
   + 0x1c4); E1 at + 0x204 and E2 at + 0x328, each reading z_errmsg through its .got cell under
   UBSan's overflow check of z_errmsg + 32 / + 56, then z_errmsg[4] = zutil.c .str.4 / z_errmsg[7] = .str.7 (ZMSG_SE /
   ZMSG_BE); the epilogue at + 0x2c08. ZMSG_SE, ZMSG_BE and adz_e12A are RE-STATED (adz_e12A with whole paths). *)
(* pc-inflate (ASan deflate's early returns, W4b part (c),          ,           ): deflate()'s ERR_RETURN exits on the
   set-17 dsl ASan image, extending             's ZdDeflZtA prefix (the frame, deflateStateCheck inline, flush <= 5):
   [adz_e12A] status FINISH with flush <> Z_FINISH (Z_STREAM_ERROR, + 0x1c0) and avail_out = 0 (Z_BUF_ERROR,
   + 0x418), each storing z_errmsg's entry into strm->msg and returning through the epilogue (+ 0x29f0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflZtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

(** z_errmsg's entries ERR_RETURN reads: [Z_STREAM_ERROR] (index 4) and [Z_BUF_ERROR] (index 7); in the both image
    zutil.c's .str.4 / .str.7 (the AddrA names d_zutil____str__4 / d_zutil____str__7) *)
(* AU (         , as the placed ASan r2 twin                               ): the two strings BY NAME. The 11-15 decimals named
   the Both image's .str.4 / .str.7, not AU's; the walk's relro reads below check that z_errmsg + 32 / + 56 hold them *)
Definition ZMSG_SE : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4.
Definition ZMSG_BE : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(** the classes: E1 = FINISH at a flush other than Z_FINISH; E2 = not E1 and no room; R = not E1 / E2, nothing
    pending, no input, flush <> Z_FINISH and RANK(flush) <= RANK(last_flush); FIN = not E1 / E2, nothing pending,
    input, FINISH (so flush = Z_FINISH). (both: above the section, so adz_e12A's whole-path statement names them) *)
Definition adz_e1 (st flush : Z) : bool := (st =? 666) && negb (flush =? 4).
Definition adz_e2 (st flush ao : Z) : bool := negb (adz_e1 st flush) && (ao =? 0).
Definition adz_cls (st flush ai ao lf pend : Z) : Prop :=
  adz_e1 st flush = true \/ adz_e2 st flush ao = true
  \/ (adz_e1 st flush = false /\ adz_e2 st flush ao = false /\ pend = 0 /\ ai = 0 /\ flush <> 4
      /\ Deflate.RANK flush <= Deflate.RANK lf)
  \/ (adz_e1 st flush = false /\ adz_e2 st flush ao = false /\ pend = 0 /\ ai <> 0 /\ st = 666).

Section Walk.
Context {rc : runConstT}.

(** the RELRO page stays unwritten across writes that miss it *)
Lemma relro_munchP : forall W (m m' : mem), DeflPremA.relro_noneA m -> munch W m m' ->
  (forall i, ABase.ARELRO_LO <= i < ABase.ARELRO_HI -> outside W i) -> DeflPremA.relro_noneA m'.
Proof.
  intros W m m' HR MU HW i Hi. rewrite MU; [exact (HR i Hi)|].
  rewrite Mem.wa_unsigned by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; lia). exact (HW i Hi).
Qed.

(** bne / beq on two small different values (ZdParamsA1.eqb_lit_neqA, word for word) *)
Lemma eqb_neqE : forall x y, -2 ^ 63 <= x < 2 ^ 63 -> -2 ^ 63 <= y < 2 ^ 63 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof. intros x y Hx Hy N. unfold bv_eqb. rewrite !unsigned_lit_wrap. apply Z.eqb_neq. Z.div_mod_to_equations. lia. Qed.

(** an 8-byte read inside the RELRO page reads the ROM, in the loader's form *)
Lemma relro_ovP : forall (m : mem) a v, DeflPremA.relro_noneA m -> ABase.ARELRO_LO <= a -> a + 8 <= ABase.ARELRO_HI ->
  rdn psegs (fun _ => None) (Z_to_bv 64 a) 8 = Some (Z_to_le_bytes 8 v) ->
  ov_read_bytes psegs m (Z_to_bv 64 a) 8 = Some (Z_to_le_bytes 8 v).
Proof.
  (*                    by conversion, not by `rewrite`: relro_rdnA speaks of `rdn Segs6a.s6a_segs m (SymEx2Expr.zw a)`,
     this goal of `rdn psegs m (Z_to_bv 64 a)` (c76: the rewrite found no subterm) *)
  intros m a v HR H1 H2 E. rewrite ov_rdn. exact (eq_trans (DeflPremA.relro_rdnA m a HR H1 H2) E).
Qed.

(** pose the RELRO read [a] = [v] at the walk's current memory (the one MU ends at) *)
Local Ltac relro_rd a v :=
  lazymatch goal with
  | HR : DeflPremA.relro_noneA ?m0, MU : munch _ ?m0 ?M |- _ =>
      let H := fresh "HRO" in
      pose proof (relro_munchP _ m0 M HR MU
                    ltac:(intros i Hi; cbn [outside]; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi;
                          repeat split; first [exact I | lia])) as H;
      let G := fresh "RRD" in
      pose proof (relro_ovP M a v H ltac:(unfold ABase.ARELRO_LO; lia) ltac:(unfold ABase.ARELRO_HI; lia)
                    ltac:(etransitivity; [vm_compute; reflexivity|]; f_equal;
                          apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity)) as G;
      clear H
  end.

(** the post the four classes share: strm->msg := z_errmsg's entry (Z_STREAM_ERROR for E1, else Z_BUF_ERROR), R / FIN
    also last_flush := flush, the frame written. [adz_e12A]: E1 / E2 (ZdDeflEarlyRA: R / FIN) *)
  (** speed (    ;          ): a Qed cut of adz_e12A (one lemma per avail_in branch of the TAIL walk; the Qed took
      4.9 s u). Its statement is the proof state there (printed by a dev-only      , written by a no-prune copy of
               's                    every context fact kept); the image / shadow values by name (   ); its proof is the
      original tactics *)
  Lemma adz_e12A_ain :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (za zf st flush ni ai no ao lf pend : Z),
    forall (ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (LO : lo + 256 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp + -256),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 5968 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 5968 <= 2 ^ 47)),
    forall (SA : id (S + 5968 <= lo ∨ sp <= S)),
    forall (PS : id (pv + 112 <= S ∨ S + 5968 <= pv)),
    forall (SI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S),
    forall (PI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv),
    forall (LI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp + -256) 256),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RS : rng RNG S 5968),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 746),
    forall (RIS : rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)),
    forall (m0 m2 m1 m3 : mem),
    forall (MI : mem_inv psegs m3),
    forall (RT : rt_cellsA m),
    forall (ZS : id (rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)])),
    forall (SC : rw_cells psegs m3 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)]),
    forall (CIN : id (rw_cells psegs m1 pv [C8 (Z_to_bv 64 ni); C4 (Z_to_bv 64 ai)])),
    forall (COUT : rw_cells psegs m3 (pv + 24) [C8 (Z_to_bv 64 no); C4 (Z_to_bv 64 ao)]),
    forall (CMSG : rw_cells psegs m3 (pv + 48) [C8 ma]),
    forall (CPEND : id (rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 pend)])),
    forall (CLF : rw_cells psegs m3 (S + 76) [C4 (Z_to_bv 64 lf)]),
    forall (SZP : u8ro psegs m3 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SZS : u8ro psegs m3 SVS (repeat (Z_to_bv 8 0) 746)),
    forall (SZE : u8ro psegs m3 (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) (repeat (Z_to_bv 8 0) 10)),
    forall (HRO : DeflPremA.relro_noneA m),
    forall (ZA : 0 < za < 2 ^ 64),
    forall (ZF : 0 < zf < 2 ^ 64),
    forall (SOK : drk_status_ok st),
    forall (FLR : 0 <= flush <= 5),
    forall (NIR : 0 <= ni < 2 ^ 64),
    forall (AIR : 0 <= ai < 2 ^ 31),
    forall (NOR : 0 < no < 2 ^ 64),
    forall (AOR : 0 <= ao < 2 ^ 31),
    forall (NIZ : id (ai ≠ 0 → ni ≠ 0)),
    forall (PDR : 0 <= pend < 2 ^ 64),
    forall (LFR : -2 <= lf <= 5),
    forall (CLS : id ((st =? 666) && negb (flush =? 4) = true ∨ negb ((st =? 666) && negb (flush =? 4)) && (ao =? 0) = true)),
    forall (KX : ∀ (m' : mem) (y5 y6 y11 y12 y13 y14 y15 y16 y17 : word), munch [(sp + -256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m' → wmono psegs m m' → mem_inv psegs m' → rt_cellsA m' → stk psegs m' lo sp → rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) then ZMSG_SE else ZMSG_BE))] → rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) || negb ((st =? 666) && negb (flush =? 4)) && (ao =? 0) then lf else flush))] → Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 x7 x8 x9 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) then -2 else -5)) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (GOT : id (rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)])),
    forall (SHV : id (rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)])),
    forall (LO0 : 0 <= lo),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 5968 <= 2 ^ 47),
    forall (SPS : 2147450880 <= SVP ∧ SVP + 14 <= 17592186044416 + 2147450880),
    forall (SSS : 2147450880 <= SVS ∧ SVS + 746 <= 17592186044416 + 2147450880),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746),
    forall (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (STR : - 2 ^ 31 <= st < 2 ^ 31),
    forall (MU : munch [(sp + -256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m3),
    forall (PV7 : Z.land pv 7 = 0),
    forall (S7 : Z.land S 7 = 0),
    forall (WM : wmono psegs m m3),
    forall (ST : stk psegs m3 lo (sp + -256)),
    forall (junk : list byte),
    forall (RD : ov_read_bytes psegs m0 (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m0 (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m0 (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (LT5 : bv_ltu (Z_to_bv 64 5) (Z_to_bv 64 flush) = false),
    forall (a6' a7' : word),
    forall (RD4 : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0]),
    forall (RD5 : ov_read_bytes psegs m0 (wa (SVP + 3)) 1 = Some [Z_to_bv 8 0]),
    forall (RD6 : ov_read_bytes psegs m2 (wa (SVP + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (AI0 : id (ai ≠ 0)),
    forall (RD7 : ov_read_bytes psegs m1 (wa (SVP + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (FR : rw_cells psegs m3 (sp + -256) [CB 104 (firstn 104 (firstn 144 (firstn 152 (firstn 160 (firstn 168 (firstn 176 (firstn 184 (firstn 192 (firstn 200 (firstn 208 (firstn 216 (firstn 224 (firstn 232 (firstn 240 (firstn 248 junk))))))))))))))); C8 (Z_to_bv 64 (SVP + 1)); C8 (Z_to_bv 64 (pv + 8)); C8 (Z_to_bv 64 flush); CB 16 (skipn 8 (skipn 8 (skipn 112 (firstn 144 (firstn 152 (firstn 160 (firstn 168 (firstn 176 (firstn 184 (firstn 192 (firstn 200 (firstn 208 (firstn 216 (firstn 224 (firstn 232 (firstn 240 (firstn 248 junk))))))))))))))))); C8 (Z_to_bv 64 pv); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 (pv + 8))) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 flush)) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 ai)) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some (Z_to_bv 64 ni)) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -256))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x30) TEmpty))))) F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bc)) fc None m3 (seg_rom psegs)).
  Proof using.   (* pin (           ): no Section variable, as adz_e12A's closed type (About, c09) *)
    intros RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS RIS m0 m2 m1 m3 MI RT ZS SC CIN COUT CMSG CPEND CLF SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 HN10 ESVP ESVS STR MU PV7 S7 WM ST junk RD RD0 RD1 RD2 RD3 LT5 a6' a7' RD4 RD5 RD6 AI0 RD7 FR.
    (* the     forms of RIS / SZE back to the numerals the walk reads (the main proof's own two steps) *)
    let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
    let b := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b) in RIS.
    let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
    change (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) with zs in SZE.
      zstep. brF_t KA2. clear KA2.
      zstep. zstep. brF_t KA3. clear KA3.
      (* add s7,s3,8 ; srl a1,s7,3 ; add s8,a1,s5 ; lb shadow(S + 8) ; beqz ; li a4,4 ; ld a2,144(sp) = pv ;
         ld a1,120(sp) = flush *)
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_true. zstep. zstep. zstep.
      (* beq a1,a4 (flush = Z_FINISH: + 0x26c), else lw status ; li a5,666 ; bne (status <> 666: + 0x26c) *)
      destruct (Z.eq_dec flush 4) as [F4|F4];
        [ zstep; brF_t K10; clear K10
        | zstep; brF_f K10; clear K10; zstep; rewrite (sx32_small st) by lia; zstep; zstep;
          destruct (Z.eq_dec st 666) as [E666|N666];
          [ subst st; brF_f K11; clear K11 | rewrite (eqb_neqE st 666) by lia; cbn [negb] ] ].
      { (* + 0x26c: lb shadow(pv + 32) ; lw avail_out ; E2 (avail_out = 0) at + 0x328: z_errmsg[7] (Z_BUF_ERROR) *)
        let pce1 := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x204) in
          lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pce1) _ _ _ _) => fail | _ => idtac end.   (* case check: not E1 *)
        hide SC. hide SZS.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
        match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
          replace ((s =? 666) && negb (fl =? 4)) with false in KX
            by (first [ rewrite F4; destruct (s =? 666); reflexivity
                      | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
        end.
        zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 32) 4. sh_rd SZP 4. zstep.
        replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
        zstep. if_true. zstep. rewrite (sx32_small ao) by lia. zstep.
        destruct (Z.eq_dec ao 0) as [AO0|AON];
          [ | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
              (* avail_out <> 0 with E1 refused: not this lemma's class *)
              exfalso; unhide CLS; destruct CLS as [C|C];
              [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
              | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
        hide COUT. hide F4. match goal with H : st <> 666 |- _ => hide H | _ => idtac end.   (* speed (    ;          ): not read after this *)
        rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX. cbn [orb andb negb] in KX. cbv iota in KX.
        brF_t K12. clear K12.
        zstep. relro_rd constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg). zstep.
        try change (bytes_le_to_Z (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)
          by (vm_compute; reflexivity).
        zstep. zstep. brF_t KO2. clear KO2.
        zstep. zstep. zstep.
        let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
          replace (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity.
        sh_rd SZE 7. zstep. zstep. if_true.
        zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_true.
        relro_rd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7). zstep.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7)
          by (vm_compute; reflexivity).
        unhide PVA. unhide PS. zstep. hide PVA. hide PS. zstep. zstep.
        (* + 0x2c08: the 13 restores ; add sp,256 ; ret ; the continuation *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 256)] => replace (a + 256) with sp by lia end).
        eapply KX; try eassumption;
          apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
      }
      { (* E1, + 0x204: z_errmsg[4] (Z_STREAM_ERROR) *)
        let pce1 := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x204) in
          lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pce1) _ _ _ _) => idtac end.   (* case check: E1 *)
        hide SC. hide SZS. hide COUT.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
        match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
          replace ((s =? 666) && negb (fl =? 4)) with true in KX
            by (rewrite (proj2 (Z.eqb_neq flush 4) F4); reflexivity)
        end.
        cbn [orb] in KX. cbv iota in KX.
        hide F4.   (* speed (    ;          ): not read after this *)
        zstep. relro_rd constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg). zstep.
        try change (bytes_le_to_Z (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)
          by (vm_compute; reflexivity).
        zstep. zstep. brF_t KO1. clear KO1.
        zstep. zstep. zstep.
        let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
          replace (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32) 3 + 2147450880) with (zs + 4) by reflexivity.
        sh_rd SZE 4. zstep. zstep. if_true.
        zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_true.
        relro_rd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4). zstep.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4)
          by (vm_compute; reflexivity).
        unhide PVA. unhide PS. zstep. hide PVA. hide PS. zstep.
        (* + 0x2c08: the 13 restores ; add sp,256 ; ret ; the continuation *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 256)] => replace (a + 256) with sp by lia end).
        eapply KX; try eassumption;
          apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
      }
      { (* + 0x26c: lb shadow(pv + 32) ; lw avail_out ; E2 (avail_out = 0) at + 0x328: z_errmsg[7] (Z_BUF_ERROR) *)
        let pce1 := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x204) in
          lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pce1) _ _ _ _) => fail | _ => idtac end.   (* case check: not E1 *)
        hide SC. hide SZS.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
        match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
          replace ((s =? 666) && negb (fl =? 4)) with false in KX
            by (first [ rewrite F4; destruct (s =? 666); reflexivity
                      | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
        end.
        zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 32) 4. sh_rd SZP 4. zstep.
        replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
        zstep. if_true. zstep. rewrite (sx32_small ao) by lia. zstep.
        destruct (Z.eq_dec ao 0) as [AO0|AON];
          [ | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
              (* avail_out <> 0 with E1 refused: not this lemma's class *)
              exfalso; unhide CLS; destruct CLS as [C|C];
              [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
              | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
        hide COUT. hide F4. match goal with H : st <> 666 |- _ => hide H | _ => idtac end.   (* speed (    ;          ): not read after this *)
        rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX. cbn [orb andb negb] in KX. cbv iota in KX.
        brF_t K12. clear K12.
        zstep. relro_rd constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg). zstep.
        try change (bytes_le_to_Z (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)
          by (vm_compute; reflexivity).
        zstep. zstep. brF_t KO2. clear KO2.
        zstep. zstep. zstep.
        let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
          replace (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity.
        sh_rd SZE 7. zstep. zstep. if_true.
        zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_true.
        relro_rd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7). zstep.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7)
          by (vm_compute; reflexivity).
        unhide PVA. unhide PS. zstep. hide PVA. hide PS. zstep. zstep.
        (* + 0x2c08: the 13 restores ; add sp,256 ; ret ; the continuation *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 256)] => replace (a + 256) with sp by lia end).
        eapply KX; try eassumption;
          apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
      }
  Qed.

  (** speed (    ;          ): a Qed cut of adz_e12A (one lemma per avail_in branch of the TAIL walk; the Qed took
      4.9 s u). Its statement is the proof state there (printed by a dev-only      , written by a no-prune copy of
               's                    every context fact kept); the image / shadow values by name (   ); its proof is the
      original tactics *)
  Lemma adz_e12A_ai0 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (za zf st flush ni ai no ao lf pend : Z),
    forall (ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (LO : lo + 256 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp + -256),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 5968 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 5968 <= 2 ^ 47)),
    forall (SA : id (S + 5968 <= lo ∨ sp <= S)),
    forall (PS : id (pv + 112 <= S ∨ S + 5968 <= pv)),
    forall (SI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S),
    forall (PI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv),
    forall (LI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp + -256) 256),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RS : rng RNG S 5968),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 746),
    forall (RIS : rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)),
    forall (m0 m2 m1 m3 : mem),
    forall (MI : mem_inv psegs m3),
    forall (RT : rt_cellsA m),
    forall (ZS : id (rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)])),
    forall (SC : rw_cells psegs m3 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)]),
    forall (CIN : id (rw_cells psegs m1 pv [C8 (Z_to_bv 64 ni); C4 (Z_to_bv 64 ai)])),
    forall (COUT : rw_cells psegs m3 (pv + 24) [C8 (Z_to_bv 64 no); C4 (Z_to_bv 64 ao)]),
    forall (CMSG : rw_cells psegs m3 (pv + 48) [C8 ma]),
    forall (CPEND : id (rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 pend)])),
    forall (CLF : rw_cells psegs m3 (S + 76) [C4 (Z_to_bv 64 lf)]),
    forall (SZP : u8ro psegs m3 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SZS : u8ro psegs m3 SVS (repeat (Z_to_bv 8 0) 746)),
    forall (SZE : u8ro psegs m3 (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) (repeat (Z_to_bv 8 0) 10)),
    forall (HRO : DeflPremA.relro_noneA m),
    forall (ZA : 0 < za < 2 ^ 64),
    forall (ZF : 0 < zf < 2 ^ 64),
    forall (SOK : drk_status_ok st),
    forall (FLR : 0 <= flush <= 5),
    forall (NIR : 0 <= ni < 2 ^ 64),
    forall (AIR : 0 <= ai < 2 ^ 31),
    forall (NOR : 0 < no < 2 ^ 64),
    forall (AOR : 0 <= ao < 2 ^ 31),
    forall (NIZ : id (ai ≠ 0 → ni ≠ 0)),
    forall (PDR : 0 <= pend < 2 ^ 64),
    forall (LFR : -2 <= lf <= 5),
    forall (CLS : id ((st =? 666) && negb (flush =? 4) = true ∨ negb ((st =? 666) && negb (flush =? 4)) && (ao =? 0) = true)),
    forall (KX : ∀ (m' : mem) (y5 y6 y11 y12 y13 y14 y15 y16 y17 : word), munch [(sp + -256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m' → wmono psegs m m' → mem_inv psegs m' → rt_cellsA m' → stk psegs m' lo sp → rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) then ZMSG_SE else ZMSG_BE))] → rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) || negb ((st =? 666) && negb (flush =? 4)) && (ao =? 0) then lf else flush))] → Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 x7 x8 x9 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) then -2 else -5)) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (GOT : id (rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)])),
    forall (SHV : id (rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)])),
    forall (LO0 : 0 <= lo),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 5968 <= 2 ^ 47),
    forall (SPS : 2147450880 <= SVP ∧ SVP + 14 <= 17592186044416 + 2147450880),
    forall (SSS : 2147450880 <= SVS ∧ SVS + 746 <= 17592186044416 + 2147450880),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746),
    forall (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (STR : - 2 ^ 31 <= st < 2 ^ 31),
    forall (MU : munch [(sp + -256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m3),
    forall (PV7 : Z.land pv 7 = 0),
    forall (S7 : Z.land S 7 = 0),
    forall (WM : wmono psegs m m3),
    forall (ST : stk psegs m3 lo (sp + -256)),
    forall (junk : list byte),
    forall (RD : ov_read_bytes psegs m0 (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m0 (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m0 (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (LT5 : bv_ltu (Z_to_bv 64 5) (Z_to_bv 64 flush) = false),
    forall (a6' a7' : word),
    forall (RD4 : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0]),
    forall (RD5 : ov_read_bytes psegs m0 (wa (SVP + 3)) 1 = Some [Z_to_bv 8 0]),
    forall (RD6 : ov_read_bytes psegs m2 (wa (SVP + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (AI0 : id (ai = 0)),
    forall (FR : rw_cells psegs m3 (sp + -256) [CB 104 (firstn 104 (firstn 144 (firstn 152 (firstn 160 (firstn 168 (firstn 176 (firstn 184 (firstn 192 (firstn 200 (firstn 208 (firstn 216 (firstn 224 (firstn 232 (firstn 240 (firstn 248 junk))))))))))))))); C8 (Z_to_bv 64 (SVP + 1)); C8 (Z_to_bv 64 (pv + 8)); C8 (Z_to_bv 64 flush); CB 16 (skipn 8 (skipn 8 (skipn 112 (firstn 144 (firstn 152 (firstn 160 (firstn 168 (firstn 176 (firstn 184 (firstn 192 (firstn 200 (firstn 208 (firstn 216 (firstn 224 (firstn 232 (firstn 240 (firstn 248 junk))))))))))))))))); C8 (Z_to_bv 64 pv); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 (pv + 8))) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 flush)) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 ai)) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -256))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some x30) TEmpty))))) F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1bc)) fc None m3 (seg_rom psegs)).
  Proof using.   (* pin (           ): no Section variable, as adz_e12A's closed type (About, c09) *)
    intros RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS RIS m0 m2 m1 m3 MI RT ZS SC CIN COUT CMSG CPEND CLF SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 HN10 ESVP ESVS STR MU PV7 S7 WM ST junk RD RD0 RD1 RD2 RD3 LT5 a6' a7' RD4 RD5 RD6 AI0 FR.
    (* the     forms of RIS / SZE back to the numerals the walk reads (the main proof's own two steps) *)
    let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
    let b := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b) in RIS.
    let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
    change (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) with zs in SZE.
      zstep. brF_t KA2. clear KA2.
      zstep. zstep. brF_t KA3. clear KA3.
      (* add s7,s3,8 ; srl a1,s7,3 ; add s8,a1,s5 ; lb shadow(S + 8) ; beqz ; li a4,4 ; ld a2,144(sp) = pv ;
         ld a1,120(sp) = flush *)
      zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_true. zstep. zstep. zstep.
      (* beq a1,a4 (flush = Z_FINISH: + 0x26c), else lw status ; li a5,666 ; bne (status <> 666: + 0x26c) *)
      destruct (Z.eq_dec flush 4) as [F4|F4];
        [ zstep; brF_t K10; clear K10
        | zstep; brF_f K10; clear K10; zstep; rewrite (sx32_small st) by lia; zstep; zstep;
          destruct (Z.eq_dec st 666) as [E666|N666];
          [ subst st; brF_f K11; clear K11 | rewrite (eqb_neqE st 666) by lia; cbn [negb] ] ].
      { (* + 0x26c: lb shadow(pv + 32) ; lw avail_out ; E2 (avail_out = 0) at + 0x328: z_errmsg[7] (Z_BUF_ERROR) *)
        let pce1 := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x204) in
          lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pce1) _ _ _ _) => fail | _ => idtac end.   (* case check: not E1 *)
        hide SC. hide SZS.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
        match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
          replace ((s =? 666) && negb (fl =? 4)) with false in KX
            by (first [ rewrite F4; destruct (s =? 666); reflexivity
                      | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
        end.
        zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 32) 4. sh_rd SZP 4. zstep.
        replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
        zstep. if_true. zstep. rewrite (sx32_small ao) by lia. zstep.
        destruct (Z.eq_dec ao 0) as [AO0|AON];
          [ | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
              (* avail_out <> 0 with E1 refused: not this lemma's class *)
              exfalso; unhide CLS; destruct CLS as [C|C];
              [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
              | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
        hide COUT. hide F4. match goal with H : st <> 666 |- _ => hide H | _ => idtac end.   (* speed (    ;          ): not read after this *)
        rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX. cbn [orb andb negb] in KX. cbv iota in KX.
        brF_t K12. clear K12.
        zstep. relro_rd constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg). zstep.
        try change (bytes_le_to_Z (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)
          by (vm_compute; reflexivity).
        zstep. zstep. brF_t KO2. clear KO2.
        zstep. zstep. zstep.
        let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
          replace (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity.
        sh_rd SZE 7. zstep. zstep. if_true.
        zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_true.
        relro_rd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7). zstep.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7)
          by (vm_compute; reflexivity).
        unhide PVA. unhide PS. zstep. hide PVA. hide PS. zstep. zstep.
        (* + 0x2c08: the 13 restores ; add sp,256 ; ret ; the continuation *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 256)] => replace (a + 256) with sp by lia end).
        eapply KX; try eassumption;
          apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
      }
      { (* E1, + 0x204: z_errmsg[4] (Z_STREAM_ERROR) *)
        let pce1 := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x204) in
          lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pce1) _ _ _ _) => idtac end.   (* case check: E1 *)
        hide SC. hide SZS. hide COUT.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
        match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
          replace ((s =? 666) && negb (fl =? 4)) with true in KX
            by (rewrite (proj2 (Z.eqb_neq flush 4) F4); reflexivity)
        end.
        cbn [orb] in KX. cbv iota in KX.
        hide F4.   (* speed (    ;          ): not read after this *)
        zstep. relro_rd constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg). zstep.
        try change (bytes_le_to_Z (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)
          by (vm_compute; reflexivity).
        zstep. zstep. brF_t KO1. clear KO1.
        zstep. zstep. zstep.
        let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
          replace (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32) 3 + 2147450880) with (zs + 4) by reflexivity.
        sh_rd SZE 4. zstep. zstep. if_true.
        zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_true.
        relro_rd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 32) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4). zstep.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__4)
          by (vm_compute; reflexivity).
        unhide PVA. unhide PS. zstep. hide PVA. hide PS. zstep.
        (* + 0x2c08: the 13 restores ; add sp,256 ; ret ; the continuation *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 256)] => replace (a + 256) with sp by lia end).
        eapply KX; try eassumption;
          apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
      }
      { (* + 0x26c: lb shadow(pv + 32) ; lw avail_out ; E2 (avail_out = 0) at + 0x328: z_errmsg[7] (Z_BUF_ERROR) *)
        let pce1 := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x204) in
          lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pce1) _ _ _ _) => fail | _ => idtac end.   (* case check: not E1 *)
        hide SC. hide SZS.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
        match type of KX with context [(?s =? 666) && negb (?fl =? 4)] =>
          replace ((s =? 666) && negb (fl =? 4)) with false in KX
            by (first [ rewrite F4; destruct (s =? 666); reflexivity
                      | rewrite (proj2 (Z.eqb_neq s 666) N666); reflexivity ])
        end.
        zstep. zstep. zstep.
        sh_atx ESVP SVP pv (pv + 32) 4. sh_rd SZP 4. zstep.
        replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
        zstep. if_true. zstep. rewrite (sx32_small ao) by lia. zstep.
        destruct (Z.eq_dec ao 0) as [AO0|AON];
          [ | rewrite (proj2 (Z.eqb_neq ao 0) AON) in KX; cbn [orb andb negb] in KX; cbv iota in KX;
              (* avail_out <> 0 with E1 refused: not this lemma's class *)
              exfalso; unhide CLS; destruct CLS as [C|C];
              [ apply andb_prop in C as (C1 & C2); apply Z.eqb_eq in C1; apply negb_true_iff, Z.eqb_neq in C2; lia
              | apply andb_prop in C as (_ & C2); apply Z.eqb_eq in C2; lia ] ].
        hide COUT. hide F4. match goal with H : st <> 666 |- _ => hide H | _ => idtac end.   (* speed (    ;          ): not read after this *)
        rewrite (proj2 (Z.eqb_eq ao 0) AO0) in KX. cbn [orb andb negb] in KX. cbv iota in KX.
        brF_t K12. clear K12.
        zstep. relro_rd constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_deflate_3) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg). zstep.
        try change (bytes_le_to_Z (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg)
          by (vm_compute; reflexivity).
        zstep. zstep. brF_t KO2. clear KO2.
        zstep. zstep. zstep.
        let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
          replace (Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) 3 + 2147450880) with (zs + 7) by reflexivity.
        sh_rd SZE 7. zstep. zstep. if_true.
        zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_true.
        relro_rd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 56) constr:(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7). zstep.
        try replace (bv_extract 0 64 (le_bytes_to_word (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7))) with (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_zutil____str__7)
          by (vm_compute; reflexivity).
        unhide PVA. unhide PS. zstep. hide PVA. hide PS. zstep. zstep.
        (* + 0x2c08: the 13 restores ; add sp,256 ; ret ; the continuation *)
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 256)] => replace (a + 256) with sp by lia end).
        eapply KX; try eassumption;
          apply (A_dkitF.rt_cellsA_hiW _ m _ RT MU WM); repeat constructor; cbn [fst]; lia.
      }
  Qed.

  (** speed (    ;          ): a Qed cut of adz_e12A (one lemma per avail_in branch of the TAIL walk; the Qed took
      4.9 s u). Its statement is the proof state there (printed by a dev-only      , written by a no-prune copy of
               's                    every context fact kept); the image / shadow values by name (   ); its proof is the
      original tactics *)
  Lemma adz_e12A_tail :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (za zf st flush ni ai no ao lf pend : Z),
    forall (ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (LO : lo + 256 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp + -256),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVM : id (0 <= pv ∧ pv + 112 <= 2147450880 ∨ 17594333495296 <= pv ∧ pv + 112 <= 2 ^ 47)),
    forall (PVA : id (pv + 112 <= lo ∨ sp <= pv)),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : id (0 <= S ∧ S + 5968 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 5968 <= 2 ^ 47)),
    forall (SA : id (S + 5968 <= lo ∨ sp <= S)),
    forall (PS : id (pv + 112 <= S ∨ S + 5968 <= pv)),
    forall (SI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S),
    forall (PI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv),
    forall (LI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp + -256) 256),
    forall (RPV : rng RNG pv 112),
    forall (SVP : Z),
    forall (RPVS : rng RNG SVP 14),
    forall (RS : rng RNG S 5968),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 746),
    forall (RIS : rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)),
    forall (m0 : mem),
    forall (MI : mem_inv psegs m0),
    forall (RT : rt_cellsA m),
    forall (ZS : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]),
    forall (SC : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)]),
    forall (CIN : rw_cells psegs m0 pv [C8 (Z_to_bv 64 ni); C4 (Z_to_bv 64 ai)]),
    forall (COUT : rw_cells psegs m0 (pv + 24) [C8 (Z_to_bv 64 no); C4 (Z_to_bv 64 ao)]),
    forall (CMSG : rw_cells psegs m0 (pv + 48) [C8 ma]),
    forall (CPEND : id (rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 pend)])),
    forall (CLF : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 lf)]),
    forall (SZP : u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 746)),
    forall (SZE : u8ro psegs m0 (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) (repeat (Z_to_bv 8 0) 10)),
    forall (HRO : DeflPremA.relro_noneA m),
    forall (ZA : 0 < za < 2 ^ 64),
    forall (ZF : 0 < zf < 2 ^ 64),
    forall (SOK : drk_status_ok st),
    forall (FLR : 0 <= flush <= 5),
    forall (NIR : 0 <= ni < 2 ^ 64),
    forall (AIR : 0 <= ai < 2 ^ 31),
    forall (NOR : 0 < no < 2 ^ 64),
    forall (AOR : 0 <= ao < 2 ^ 31),
    forall (NIZ : id (ai ≠ 0 → ni ≠ 0)),
    forall (PDR : 0 <= pend < 2 ^ 64),
    forall (LFR : -2 <= lf <= 5),
    forall (CLS : id ((st =? 666) && negb (flush =? 4) = true ∨ negb ((st =? 666) && negb (flush =? 4)) && (ao =? 0) = true)),
    forall (KX : ∀ (m' : mem) (y5 y6 y11 y12 y13 y14 y15 y16 y17 : word), munch [(sp + -256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m' → wmono psegs m m' → mem_inv psegs m' → rt_cellsA m' → stk psegs m' lo sp → rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) then ZMSG_SE else ZMSG_BE))] → rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) || negb ((st =? 666) && negb (flush =? 4)) && (ao =? 0) then lf else flush))] → Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 x7 x8 x9 (Z_to_bv 64 (if (st =? 666) && negb (flush =? 4) then -2 else -5)) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (GOT : id (rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)])),
    forall (SHV : id (rw_cells psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)])),
    forall (LO0 : 0 <= lo),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 5968 <= 2 ^ 47),
    forall (SPS : 2147450880 <= SVP ∧ SVP + 14 <= 17592186044416 + 2147450880),
    forall (SSS : 2147450880 <= SVS ∧ SVS + 746 <= 17592186044416 + 2147450880),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746),
    forall (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (STR : - 2 ^ 31 <= st < 2 ^ 31),
    forall (MU : munch [(sp + -256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m0),
    forall (PV7 : Z.land pv 7 = 0),
    forall (S7 : Z.land S 7 = 0),
    forall (WM : wmono psegs m m0),
    forall (ST : stk psegs m0 lo (sp + -256)),
    forall (junk : list byte),
    forall (FR : rw_cells psegs m0 (sp + -256) [CB 152 (firstn 152 (firstn 160 (firstn 168 (firstn 176 (firstn 184 (firstn 192 (firstn 200 (firstn 208 (firstn 216 (firstn 224 (firstn 232 (firstn 240 (firstn 248 junk))))))))))))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (RD : ov_read_bytes psegs m0 (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m0 (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m0 (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    forall (LT5 : bv_ltu (Z_to_bv 64 5) (Z_to_bv 64 flush) = false),
    ∀ a6' a7' : word, evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 (sp + -256)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 flush) (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7)) a6' a7' x18 x19 x20 (Z_to_bv 64 2147450880) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x134)) fc None m0 (seg_rom psegs)).
  Proof using.   (* pin (           ): no Section variable, as adz_e12A's closed type (About, c09) *)
    intros RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS RIS m0 MI RT ZS SC CIN COUT CMSG CPEND CLF SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 HN10 ESVP ESVS STR MU PV7 S7 WM ST junk FR RD RD0 RD1 RD2 RD3 LT5.
    (* the     forms of RIS / SZE back to the numerals the walk reads (the main proof's own two steps) *)
    let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
    let b := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b) in RIS.
    let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
    change (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) with zs in SZE.
  { intros a6' a7'.
    (* li a4,5 ; bgeu a4,a1 (taken: flush <= 5) ; lbu a4,0(a5) = shadow(pv + 56) ; beqz *)
    zstep. zstep. rewrite LT5. cbn [negb]. sh_rd SZP 7. zstep. zstep. if_true.
    (* add a3,a2,24 ; srl a4 ; add a4,a4,s5 ; lbu shadow(pv + 24) ; beqz ; ld a3 = next_out ; sd a2,144(sp) ;
       beqz a3 (not taken) *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 24) 3. sh_rd SZP 3. zstep. zstep. if_true.
    zstep. unhide PVA. unhide SA. zstep. hide PVA. hide SA. zstep. brF_f K7. clear K7.
    (* add a5,a2,8 ; srl a3,a5,3 ; add a3,a3,s5 ; sd a3,104(sp) ; lb a3 = shadow(pv + 8) ; ld s3 = state ; beqz a3 *)
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 8) 1. unhide PVA. unhide SA. zstep. hide PVA. hide SA.
    sh_rd SZP 1. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. zstep. if_true.
    hide ZS.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
    (* sd a5,112(sp) ; lw a3 = avail_in ; beqz a3 *)
    unhide PVA. unhide SA. zstep. hide PVA. hide SA. zstep. rewrite (sx32_small ai) by lia.
    (* speed (    ;          , the ASan twin's form): the two avail_in branches as focused blocks (ai = 0, then
       ai <> 0), each walked in one-goal sentences; in each, the three cases as focused blocks in the goal order the
       destructs leave (F4, E666, N666), each block checking its case by the pc first; the tactics are the original's *)
    destruct (Z.eq_dec ai 0) as [AI0|AI0].
    { (* avail_in = 0: beqz a3 taken *)
      zstep. brF_t K8. clear K8.
      hide AI0.   (* speed (    ;          ): not read after the avail_in test *)
      hide CIN.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
      (* + 0x1b8: sd a1,120(sp) ; bnez s3 (taken: the state is not NULL) ; and a1,s3,7 ; beqz a1 (taken: 8-aligned) *)
      unhide PVA. unhide SA. zstep. hide PVA. hide SA.
      exact (adz_e12A_ai0 RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS RIS m0 m2 m1 m3 MI RT ZS SC CIN COUT CMSG CPEND CLF SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 HN10 ESVP ESVS STR MU PV7 S7 WM ST junk RD RD0 RD1 RD2 RD3 LT5 a6' a7' RD4 RD5 RD6 AI0 FR).
    }
    { (* avail_in <> 0: beqz a3 not taken *)
      zstep. brF_f K8. clear K8.
      (* srl a4,a2,3 ; add a4,a4,s5 ; lbu shadow(pv) ; beqz ; ld a2 = next_in ; beqz a2 (not taken) *)
      zstep. zstep. replace (Z.shiftr pv 3 + 2147450880) with (SVP + 0) by (unfold id in ESVP; rewrite ESVP; lia).
      sh_rd SZP 0. zstep. zstep. if_true. zstep.
      unhide NIZ. zstep. brF_f K9. clear K9. hide NIZ.
      hide AI0.   (* speed (    ;          ): not read after the avail_in test *)
      hide CIN.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
      (* + 0x1b8: sd a1,120(sp) ; bnez s3 (taken: the state is not NULL) ; and a1,s3,7 ; beqz a1 (taken: 8-aligned) *)
      unhide PVA. unhide SA. zstep. hide PVA. hide SA.
      exact (adz_e12A_ain RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS RIS m0 m2 m1 m3 MI RT ZS SC CIN COUT CMSG CPEND CLF SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 HN10 ESVP ESVS STR MU PV7 S7 WM ST junk RD RD0 RD1 RD2 RD3 LT5 a6' a7' RD4 RD5 RD6 AI0 RD7 FR).
    }
  }
  Qed.

Lemma adz_e12A : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st flush ni ai no ao lf pend : Z) (ma : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflZtA.adzA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflZtA.adzA_fp RNG sp pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 st)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 ni); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 ai)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 24) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 no); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 ao)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 ma] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pend)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 76) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 lf)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 80 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.relro_noneA m ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_status_ok st -> 0 <= flush <= 5 ->
  0 <= ni < 2 ^ 64 -> 0 <= ai < 2 ^ 31 -> 0 < no < 2 ^ 64 -> 0 <= ao < 2 ^ 31 -> (ai <> 0 -> ni <> 0) ->
  0 <= pend < 2 ^ 64 -> -2 <= lf <= 5 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.adz_e1 st flush = true \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.adz_e2 st flush ao = true ->
  (*                  , zlib 1.4 image: deflate's early part also writes t1 (x6: `add t1,a3,s2` at + 0x15c, the shadow
     address of strm->avail_in), so the exit state's x6 is a fresh [y6] (1.3.1 kept x6) *)
  (forall (m' : mem) (y5 y6 y11 y12 y13 y14 y15 y16 y17 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.adz_e1 st flush then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.ZMSG_SE else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.ZMSG_BE))] ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 76)
       [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.adz_e1 st flush || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.adz_e2 st flush ao then lf else flush))] ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 x7 x8 x9
               (Z_to_bv 64 (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflEarlyA.adz_e1 st flush then -2 else -5)) y11 y12 y13 y14
               y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 flush) x12
             x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP RIS ST MI RT ZS SC CIN COUT CMSG CPEND CLF
    SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX.
  unfold adz_e2, adz_e1 in CLS. unfold adz_e2, adz_e1 in KX. hide CLS.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  hide PVA. hide SA. hide PS.
  hide NIZ.   (* speed (    ;          ): read only at the ai <> 0 branch's next_in test (unhidden there) *)
  hide CPEND.   (* speed (    ;          ): pending is not read on these paths *)
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  (* AU (         , the ASan twin's form): the image shadow premise as numerals, the form the walk below uses *)
  let a := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  let b := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b) in RIS.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  hide PVM. hide SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS, SZE. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al AddrAU.d_z_errmsg 80) in SZE by (clear; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  change (Z.to_nat (80 / 8)) with 10%nat in SZE.
  unfold shadow_of in SZP, SZS, SZE, RPVS, RSS. unfold SHB in SZP, SZS, SZE, RPVS, RSS, SHV.
  (* AU (         , the ASan twin's form): z_errmsg's shadow byte address computed from the AU name (the 11-15 numeral was
     the Both image's) *)
  let zs := eval vm_compute in (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) in
  change (Z.shiftr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg 3 + 2147450880) with zs in SZE.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  pose proof (munch_refl [(sp - 256, sp); (pv + 48, pv + 56); (S + 76, S + 80)] m) as MU.
  (* both: the facts the inserted alignment checks close on (`strm & 7`, `state & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  pose proof (wmono_refl psegs m) as WM.
  (* the both deflate: addi sp,-256 ; the 13 saves ; mv a2,a0 ; li a0,-2 ; bnez a2 (taken). SHB lives in
     s5 (x21) *)
  zstep. carve_frame 256%nat ST. unhide PVA. unhide SA.
  (* speed (    ;          , the ASan twin's form): the 13 saves one sentence each (do 13 zstep took 15.6 s u) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  hide PVA. hide SA.
  zstep. zstep. zstep. brF_t K0. clear K0.
  (* + 0x48: and a3,a2,7 ; beqz a3 (taken: strm 8-aligned) *)
  zstep. zstep. brF_t KA0. clear KA0.
  (* auipc ; ld GOT ; ld s5 = SHB ; add a3,a2,64 ; srl ; add ; lbu shadow(pv + 64) ; beqz ; ld zalloc ; bnez *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  hide GOT. hide SHV.   (* speed (    ;          ): its last read is above; later stores carry fewer facts *)
  zstep. zstep. if_true. zstep. zstep. brF_t K1. clear K1.
  (* add a3,a2,72 ; srl ; add ; lbu shadow(pv + 72) ; beqz ; ld zfree ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_true. zstep. zstep. brF_t K2. clear K2.
  (* add a3,a2,56 ; srl a5 ; add a5 ; lbu shadow(pv + 56) ; beqz ; ld state ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_true. zstep. zstep. brF_t K3. clear K3.
  (* + 0xcc: and a6,a4,7 ; beqz a6 (taken: state 8-aligned) *)
  zstep. zstep. brF_t KA1. clear KA1.
  (* srl a6,a4,3 ; add ; lbu shadow(S) ; beqz ; ld state->strm ; beq a6,a2 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_true. zstep. zstep. brF_t K4. clear K4.
  (* add a4,a4,8 ; srl ; add ; lb shadow(S + 8) ; beqz ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_true. zstep. rewrite (sx32_small st) by lia.
  assert (LT5 : bv_ltu (Z_to_bv 64 5) (Z_to_bv 64 flush) = false).
  { destruct (bv_ltu (Z_to_bv 64 5) (Z_to_bv 64 flush)) eqn:E; [| reflexivity].
    apply (ZdDeflZtA.ltu_cZ 5 flush ltac:(lia) ltac:(lia)) in E. lia. }
  (* + 0x134, once for every status the check accepts (a6 / a7 hold the test's scratch) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a6' a7' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -256)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2))
                 (Z_to_bv 64 flush) (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 st) (Z_to_bv 64 (SVP + 7))
                 a6' a7' x18 x19 x20 (Z_to_bv 64 2147450880) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflate + 0x134)) fc None M0 (seg_rom psegs)))
  end.
  exact (adz_e12A_tail RNG F fc sp lo pv S Q m za zf st flush ni ai no ao lf pend ma x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS RIS m0 MI RT ZS SC CIN COUT CMSG CPEND CLF SZP SZS SZE HRO ZA ZF SOK FLR NIR AIR NOR AOR NIZ PDR LFR CLS KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 HN10 ESVP ESVS STR MU PV7 S7 WM ST junk FR RD RD0 RD1 RD2 RD3 LT5).
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  (* each status's test, to + 0x134: 42 (bltu taken ; li 666 ; beq not taken ; li 42 ; beq taken), the bitmask
     statuses (bltu not taken ; the mask bit ; beqz not taken), 666 (bltu taken ; li 666 ; beq taken) *)
  1: zstep; zstep; zstep; brF_t K5; clear K5; zstep; zstep; brF_f K6; clear K6; zstep; zstep; brF_t K5; clear K5.
  2-7: zstep; zstep; zstep; brF_f K5; clear K5; zstep; zstep; zstep; zstep; zstep; brF_f K6; clear K6.
  8: zstep; zstep; zstep; brF_t K5; clear K5; zstep; zstep; brF_t K6; clear K6.
  all: apply TAIL.
Qed.

End Walk.
