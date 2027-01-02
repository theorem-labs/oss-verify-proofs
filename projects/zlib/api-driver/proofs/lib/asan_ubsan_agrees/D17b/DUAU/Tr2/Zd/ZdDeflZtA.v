(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 d3d0ecfe9d9bf361aba0ffad39bf41c9 *)
(*                    (      's cut): the BOTH walk of DUA/Zd/ZdDeflZtA.v (template md5         ) on the both deflate
   (both listing l.99522-     , the status tail l.99673-     , the epilogue l.102341-      ). What the both code does
   differently: a 256-byte frame (the same 13 saves); UBSan's `strm & 7` (+ 0x48) and `state & 7` (+ 0xcc) checks, each
   an `and ; beqz` over a `j` to unimp, closed by pv mod 8 = 0 and S mod 8 = 0; a5 / a6 / a7 carry the shadow address,
   the alignment test and the status's bit test, so the post's a6 / a7 are fresh (y16 / y17: the OLD/NEW row
                         ); the image's range ends at its top (AddrAU.img_hi on AU;            no absolute address); the bad flush jumps to the epilogue at + 0x2c08.
   adzA_geo, adzA_fp and adz_badflushA are RE-STATED with whole paths; ltu_cZ is kept. *)
(*              (ASan deflate at flush > Z_BLOCK,           ;       's arm-10 gap 1,                      ): deflate()'s
   entry on the set-17 dsl ASan image (partd/dis/a_deflate.s is set 16; the offsets are the same) in the footprint form,
   ZdParamsA1.apa_headA's recipe: [adz_badflushA] the 352-byte frame, deflateStateCheck inline (the status by the
   57 .. 113 bitmask or 42 / 666), then `flush > Z_BLOCK` (unsigned, so a negative flush too): the epilogue (+ 0x29f0)
   with a0 = Z_STREAM_ERROR, nothing written but the frame. deflate_run6agF's DKH caps flush at 5, so deflate_hkGA r2's
   flush 6 case runs here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

(** ZdParamsA1.ltu_cA, word for word (r1, W4b(d): zd/pa is not laid, so this file does not read it) *)
Lemma ltu_cZ : forall c x, 0 <= c < 2 ^ 31 -> -2 ^ 63 <= x < 2 ^ 63 ->
  bv_ltu (Z_to_bv 64 c) (Z_to_bv 64 x) = true <-> (x < 0 \/ c < x).
Proof.
  intros c x Hc H. unfold bv_ltu. rewrite !unsigned_lit_wrap, Z.ltb_lt.
  rewrite (Z.mod_small c) by lia. Z.div_mod_to_equations. lia.
Qed.

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv and the state S apart from it *)
Definition adzA_geo (sp lo pv S : Z) : Prop :=
  lo + 256 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 256
  /\ 0 < pv /\ pv mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state with their shadow *)
Definition adzA_fp (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp pv S : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 256) 256 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section Walk.
Context {rc : runConstT}.

(* + 0x134: li a4,5 ; bgeu a4,a1 (not taken: flush > 5 unsigned) ; j + 0x2c08 ; the 13 restores ; add sp ; ret *)
Local Ltac ztail FR ST sp KX RT flush FLR FLB :=
  zstep; zstep;
  rewrite (proj2 (ltu_cZ 5 flush ltac:(lia) FLR) FLB); cbn [negb];
  zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  try (match goal with |- context [Z_to_bv 64 (?a + 256)] => replace (a + 256) with sp by lia end);
  eapply KX; try eassumption; eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia].

(** deflate(strm = pv, flush) with flush outside 0 .. Z_BLOCK: Z_STREAM_ERROR, only the frame written *)
  (** speed (    ;          ): the status cases of adz_badflushA (from `destruct SOK`) as their own lemma, so neither Qed
      is over 2 s (one Qed took 2.59 s). Its statement is the proof state there (printed by a dev-only      , written by
      a no-prune copy of          's                    every context fact kept; the layout constants as the text's own
      numerals, the image range in its     form); its proof is the original tactics *)
  Lemma adz_badflushA_tail :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv S : Z),
    forall (Q : machine_state → Prop),
    forall (m : mem),
    forall (za zf st flush : Z),
    forall (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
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
    forall (m0 : mem),
    forall (MI : mem_inv psegs m0),
    forall (RT : rt_cellsA m),
    forall (ZS : rw_cells psegs m0 (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]),
    forall (SC : rw_cells psegs m0 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)]),
    forall (SZP : u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14)),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 746)),
    forall (ZA : 0 < za < 2 ^ 64),
    forall (ZF : 0 < zf < 2 ^ 64),
    forall (SOK : 42 = st ∨ 57 = st ∨ 69 = st ∨ 73 = st ∨ 91 = st ∨ 103 = st ∨ 113 = st ∨ 666 = st ∨ False),
    forall (FLR : - 2 ^ 63 <= flush < 2 ^ 63),
    forall (FLB : flush < 0 ∨ 5 < flush),
    forall (KX : ∀ (m' : mem) (y13 y14 y15 y16 y17 : word), munch [(sp + -256, sp)] m m' → wmono psegs m m' → mem_inv psegs m' → rt_cellsA m' → stk psegs m' lo sp → Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 flush) (Z_to_bv 64 pv) y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (GOT : rw_cells psegs m0 AddrAU.a__Z23MemcmpInterceptorCommonPvPFiPKvS1_mES1_S1_m_2 [C8 (Z_to_bv 64 AddrAU.d___asan_shadow_memory_dynamic_address)]),
    forall (SHV : rw_cells psegs m0 AddrAU.d___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 2147450880)]),
    forall (LO0 : 0 <= lo),
    forall (PVR : 0 < pv ∧ pv + 112 <= 2 ^ 47),
    forall (SR : 0 < S ∧ S + 5968 <= 2 ^ 47),
    forall (SPS : 2147450880 <= SVP ∧ SVP + 14 <= 17592186044416 + 2147450880),
    forall (SSS : 2147450880 <= SVS ∧ SVS + 746 <= 17592186044416 + 2147450880),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746),
    forall (ESVP : id (SVP = pv ≫ 3 + 2147450880)),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (STR : - 2 ^ 31 <= st < 2 ^ 31),
    forall (MU : munch [(sp + -256, sp)] m m0),
    forall (WM : wmono psegs m m0),
    forall (PV7 : Z.land pv 7 = 0),
    forall (S7 : Z.land S 7 = 0),
    forall (ST : stk psegs m0 lo (sp + -256)),
    forall (junk : list byte),
    forall (FR : rw_cells psegs m0 (sp + -256) [CB 152 (firstn 152 (firstn 160 (firstn 168 (firstn 176 (firstn 184 (firstn 192 (firstn 200 (firstn 208 (firstn 216 (firstn 224 (firstn 232 (firstn 240 (firstn 248 junk))))))))))))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (RD : ov_read_bytes psegs m0 (wa (SVP + 8)) 1 = Some [Z_to_bv 8 0]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVP + 9)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVP + 7)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m0 (wa (SVS + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m0 (wa (SVS + 1)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some x31) TEmpty) (Some (Z_to_bv 64 (SVP + 7))) TEmpty) (Some x7) (TNode TEmpty (Some x23) TEmpty)) (Some x3) (TNode (TNode TEmpty (Some x19) TEmpty) (Some (Z_to_bv 64 flush)) (TNode TEmpty (Some x27) TEmpty))) (Some x1) (TNode (TNode (TNode TEmpty (Some x17) TEmpty) (Some x9) (TNode TEmpty (Some x25) TEmpty)) (Some x5) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 (pv + 56))) (TNode TEmpty (Some x29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 0)) TEmpty) (Some x8) (TNode TEmpty (Some x24) TEmpty)) (Some x4) (TNode (TNode TEmpty (Some x20) TEmpty) (Some (Z_to_bv 64 pv)) (TNode TEmpty (Some x28) TEmpty))) (Some (Z_to_bv 64 (sp + -256))) (TNode (TNode (TNode TEmpty (Some x18) TEmpty) (Some (Z_to_bv 64 (-2))) (TNode TEmpty (Some x26) TEmpty)) (Some x6) (TNode (TNode TEmpty (Some x22) TEmpty) (Some (Z_to_bv 64 st)) (TNode TEmpty (Some x30) TEmpty))))) F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x114)) fc None m0 (seg_rom psegs)).
  Proof using.   (* pin (           ): no Section variable, as the closed type of the port (About, c09) *)
    intros RNG F fc sp lo pv S Q m za zf st flush x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT ZS SC SZP SZS ZA ZF SOK FLR FLB KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 ESVP ESVS STR MU WM PV7 S7 ST junk FR RD RD0 RD1 RD2 RD3.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42: add ; li ; bltu taken ; li 666 ; beq not taken ; li 42 ; beq taken *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_t K7. clear K7.
    ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - (* 666: bltu taken ; li 666 ; beq taken *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  Qed.

Lemma adz_badflushA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st flush : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflZtA.adzA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflZtA.adzA_fp RNG sp pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 st)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_status_ok st -> -2 ^ 63 <= flush < 2 ^ 63 -> (flush < 0 \/ 5 < flush) ->
  (forall (m' : mem) (y13 y14 y15 y16 y17 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 256, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 flush) (Z_to_bv 64 pv) y13 y14
               y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 flush) x12
             x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof using.   (* pin (           ): no Section variable, as the closed type of the port (About, c09) *)
  intros RNG F fc sp lo pv S Q m za zf st flush x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SZP SZS ZA ZF SOK FLR FLB KX.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  hide PVA. hide SA. hide PS.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  hide PVM. hide SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  pose proof (munch_refl [(sp - 256, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* both: the facts the inserted alignment checks close on (`strm & 7`, `state & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  (* addi sp,-256 ; the 13 saves ; mv a2,a0 ; li a0,-2 ; bnez a2 (taken) *)
  zstep. carve_frame 256%nat ST. unhide PVA. unhide SA.
  (* speed (    ;          , the placed ASan twin's form): the 13 saves, one sentence each (do 13 zstep took 9.4 s u) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  hide PVA. hide SA.
  zstep. zstep. zstep. brF_t K0. clear K0.
  (* + 0x48: and a3,a2,7 ; beqz a3 (taken: strm 8-aligned) *)
  zstep. zstep. brF_t KA0. clear KA0.
  (* auipc ; ld GOT ; ld s5 = SHB ; add a3,a2,64 ; srl ; add ; lbu shadow(pv + 64) ; beqz ; ld zalloc ; bnez *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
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
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  exact (adz_badflushA_tail RNG F fc sp lo pv S Q m za zf st flush x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV SVP RPVS RS SVS RSS m0 MI RT ZS SC SZP SZS ZA ZF SOK FLR FLB KX GOT SHV LO0 PVR SR SPS SSS HN14 HN744 ESVP ESVS STR MU WM PV7 S7 ST junk FR RD RD0 RD1 RD2 RD3).
Qed.

End Walk.
