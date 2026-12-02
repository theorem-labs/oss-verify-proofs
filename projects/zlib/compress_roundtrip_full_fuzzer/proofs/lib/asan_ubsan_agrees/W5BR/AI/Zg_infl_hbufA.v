(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* B twin (unit-d,           ;           s2(c)):                             (a copy of        's                 ) over                        , md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                       md5                                 ; global table                     (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N6a]                          NEW. The A hbuf crc kit. inflate.c's CRC2 / CRC4 in the RT ASan image store the
   hold's low bytes into the fake frame's 4-byte hbuf at Fr + 32 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.ifake's CB 4 cell; its shadow byte 04 at
   shad Fr + 4) and call crc32 (       ) on it: HEAD's gzip branch (       ..       ), FLAGS (       ..       ), TIME,
   OS and EXLEN.  The plain twin is                 (whose hbuf is the real frame's junk cell at sp + 116).
   - hb_acc: the hbuf's 4 bytes are addressable (from ifake's shadow);
   - hb_bytes2 / hb_bytes4: zs's split of the CB 4 cell after the byte stores gives crc32's bytes_at;
   - hb_merge: the split cell back to one CB (for ifake at the close);
   - hb_crcA: crc32_specA at B = Fr + 32 with every side condition discharged from ix_ok / IΣ / ART;
   - writes into the hbuf are client writes (wclient_hb), keep ifake (ifake_munch_hb) and keep the CP agreement
     (CP_not_fr, CP_agree_fr): the fake frame is in rt_frames but not in the caller frames ix_cfr;
   - hb_prep poses the apartness facts the byte stores and the closes need; hb_close_imem / hb_close_imemk are
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.ma_close_imem / _imemk for a footprint holding (Fr + 32, Fr + 36). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_crc32_ifaceB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzCrcA.CrcB_wrap.   (* crc32 at this image, qualified *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).

(** * Memory facts about the hbuf *)

(** the hbuf's 4 bytes are addressable: ifake's shadow byte 04 is shad (Fr + 32) *)
Lemma hb_acc : forall (m : mem) Fr, Fr mod 32 = 0 -> 0 <= Fr -> rw_cells asegs m (shad Fr) ifake_sh -> acc asegs m (Fr + 32) 4.
Proof.
  intros m Fr H32 H0 [[_ Hb] _].
  apply (acc_ushadow asegs m (Fr + 32) 4); [lia| lia| lia|].
  replace (ushadow 4) with [Z_to_bv 8 4] by reflexivity.
  replace (shad (Fr + 32)) with (shad Fr + Z.of_nat 4) by (unfold shad; Z.div_mod_to_equations; lia).
  apply (bytes_at_nth1 asegs m (shad Fr) (cells_bytes ifake_sh) 4%nat (Z_to_bv 8 4) Hb). reflexivity.
Qed.

(** zs splits the CB 4 cell for CRC2's two byte stores into C1; C1; CB 2 and for CRC4's four into C1 x4 *)
Lemma hb_bytes2 : forall (m : mem) A b0 b1 rest, rw_cells asegs m A (C1 b0 :: C1 b1 :: rest) -> bytes_at asegs m A [b0; b1].
Proof.
  intros m A b0 b1 rest [[_ Hb] _]. cbn [cells_bytes cbytes app] in Hb.
  change (b0 :: b1 :: cells_bytes rest) with ([b0; b1] ++ cells_bytes rest) in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

Lemma hb_bytes4 : forall (m : mem) A b0 b1 b2 b3 rest, rw_cells asegs m A (C1 b0 :: C1 b1 :: C1 b2 :: C1 b3 :: rest) ->
  bytes_at asegs m A [b0; b1; b2; b3].
Proof.
  intros m A b0 b1 b2 b3 rest [[_ Hb] _]. cbn [cells_bytes cbytes app] in Hb.
  change (b0 :: b1 :: b2 :: b3 :: cells_bytes rest) with ([b0; b1; b2; b3] ++ cells_bytes rest) in Hb.
  apply bytes_at_app in Hb. exact (proj1 Hb).
Qed.

(** the split cell back to one CB *)
Lemma hb_merge : forall (m : mem) A cs, rw_cells asegs m A cs -> rw_cells asegs m A [CB (cells_size cs) (cells_bytes cs)].
Proof. intros m A cs H. exact (rw_cells_merge asegs m A [] cs [] ltac:(rewrite app_nil_r; exact H)). Qed.

Ltac hb_merge_in H :=
  apply hb_merge in H; cbn [cells_size cells_bytes cbytes csize app Nat.add] in H.

(** ifake after a footprint that may hold the hbuf, with the hbuf's cell known at the new memory *)
Lemma ifake_munch_hb : forall X W (m m' : mem), ifake X m -> munch W m m' -> wmono asegs m m' ->
  (forall lo hi, In (lo, hi) W -> (hi <= ix_Fr X \/ ix_Fr X + 24 <= lo) /\ (hi <= shad (ix_Fr X) \/ shad (ix_Fr X) + 8 <= lo)) ->
  (exists hb, rw_cells asegs m' (ix_Fr X + 32) [CB 4 hb]) -> ifake X m'.
Proof.
  intros X W m m' (K1 & _ & K3) MU WM HW HB.
  assert (D : forall a n, ix_Fr X <= a -> a + n <= ix_Fr X + 24 -> disjoint_from W a n).
  { intros a n H1 H2. apply disjoint_from_intro. intros lo hi Hin. destruct (HW lo hi Hin) as [[|] _]; lia. }
  assert (D2 : disjoint_from W (shad (ix_Fr X)) 8).
  { apply disjoint_from_intro. intros lo hi Hin. destruct (HW lo hi Hin) as [_ [|]]; lia. }
  split; [| split; [exact HB|]].
  - eapply rw_cells_transport; [exact K1| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. apply D; lia.
  - eapply rw_cells_transport; [exact K3| exact MU| exact WM|]. unfold ifake_sh. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact D2.
Qed.

Section HB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** the hbuf is client memory: inside the fake frame (Fr, 0), which IΣ puts first in rt_frames *)
Lemma wclient_hb : forall X Σ W, ix_ok X -> IΣ RT X Σ -> wclient W (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X) ->
  wclient ((ix_Fr X + 32, ix_Fr X + 36) :: W) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ W XO (LV & FRS & SP0) HW. apply wclient_cons; [| exact HW].
  intros x Hx. right; right; right; left. exists (ix_Fr X), 0%nat. rewrite FRS. unfold ix_frames.
  split; [left; reflexivity| change (fs_size 0) with 64; lia].
Qed.

(** no address of the fake frame is caller-preserved (CP): CP's frames are the caller frames ix_cfr, apart from
    (Fr, 0) (af_frames_disj) and from its shadow (af_fshadow_apart); the live chunks are apart from it (ix_fr_apart) *)
Lemma CP_not_fr : forall X Σ (m : mem) x, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> CP X x -> ~ (ix_Fr X <= x < ix_Fr X + 64).
Proof.
  intros X Σ m x XO HS HA [HC _] R. pose proof HS as (LV & FRS & SP0).
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as XFr.
  destruct HC as [H|[H|[H|[H|H]]]].
  - lia.
  - destruct H as [(lo & hi & Hin & Hr) _]. unfold CLIENT_STATIC in Hin.
    (* B: ix_ok's xo_fr gives only          <= Fr, inside CLIENT_STATIC's last range; ART puts the fake frame at or above SEGTOP_A (        ) *)
    pose proof (af_frames_range RT AF Σ m (ix_Fr X) 0%nat HA ltac:(rewrite FRS; unfold ix_frames; left; reflexivity)) as (_ & _ & FRG & _).
    change (fs_size 0) with 64 in FRG. unfold SEGTOP_A in FRG.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia.
  - destruct H as (p & n & INp & Hp). pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (_ & _ & _ & FRL).
    destruct (FRL p n INp); lia.
  - destruct H as (f & k & INf & Hf).
    destruct (af_frames_disj RT AF Σ m (ix_Fr X) 0%nat f k [] (ix_cfr X) HA ltac:(rewrite FRS; reflexivity) INf) as [D|D];
      try change (fs_size 0) with 64 in D; lia.
  - destruct H as (f & k & INf & Hf).
    assert (INf' : In (f, k) (rt_frames RT Σ)) by (rewrite FRS; right; exact INf).
    destruct (af_fshadow_apart RT AF Σ m f k HA INf') as (_ & FF).
    destruct (FF (ix_Fr X) 0%nat ltac:(rewrite FRS; left; reflexivity)) as [D|D]; try change (fs_size 0) with 64 in D; lia.
Qed.

(** CP_agree for a footprint that may also hold fake-frame addresses *)
Lemma CP_agree_fr : forall X Σ (m0 m m' : mem) W, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> agree_on (CP X) m0 m -> munch W m m' ->
  (forall lo hi x, In (lo, hi) W -> lo <= x < hi ->
     (ix_lo X <= x < bv_unsigned (ix_sp X)) \/ ~ outside (ix_W X) x \/ (ix_Fr X <= x < ix_Fr X + 64)) ->
  agree_on (CP X) m0 m'.
Proof using RT AF.
  intros X Σ m0 m m' W XO HS HA AG MU HW. apply (agree_trans _ _ _ _ AG). apply (agree_of_munch _ _ _ _ MU). intros x CPx.
  destruct (outside_dec W x) as [O | (lo & hi & Hin & R)]; [exact O|]. exfalso.
  destruct (HW lo hi x Hin R) as [K | [K | K]]; [| exact (K (proj2 CPx)) | exact (CP_not_fr X Σ m x XO HS HA CPx K)].
  destruct (CP_low RT AF X Σ m x XO HS HA CPx); lia.
Qed.

(** crc32 (        at RT-both) on the hbuf: Zg_crc32_ifaceB.crc32_specB at B = Fr + 32, n <= 4 bytes, sp = inflate's sp, stack bottom ix_lo *)
Lemma hb_crcA : forall Σ X (m : mem) crc (d : list byte)
    (ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> mem_inv asegs m -> stk asegs m (ix_lo X) (ix_spb X) ->
  rw_cells asegs m (shad (ix_Fr X)) ifake_sh -> bytes_at asegs m (ix_Fr X + 32) d -> (0 < length d <= 4)%nat -> 0 <= crc < 2^64 ->
  evt asegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_crc32_ifaceB.crc32_postB ra (wz (ix_spb X)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) (ix_lo X) m)
      (MS (mkR ra (wz (ix_spb X)) gp tp t0 t1 t2 s0 s1 (wz crc) (wz (ix_Fr X + 32)) (wz (Z.of_nat (length d))) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)   (* [B14] a generic call state: no home permutation *)
          F (wz Zg_crc32_ifaceB.ZB_CRC32) fc None m (seg_rom asegs)).
Proof using AF.
  intros Σ X m crc d ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc XO HS HA MI STK SH BY LD RC.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_fr _ XO) as XFr. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; lia).
  pose proof (hb_acc m (ix_Fr X) ltac:(lia) ltac:(lia) SH) as ACC.
  apply (CrcB_wrap.crc32_specB_iface RT AF Σ (ix_lo X) crc (ix_Fr X + 32) d).
  - exact MI.
  - exact (af_client_consts RT AF Σ m HA).
  - exact HA.
  - rewrite SP0. lia.
  - rewrite EUB. exact STK.
  - rewrite EUB. unfold Zg_crc32_ifaceB.ZB_CRC32_STACK. lia.
  - rewrite EUB. unfold USTACK_TOP. lia.
  - exact RC.
  - lia.
  - lia.
  - lia.
  - left. lia.
  - exact BY.
  - apply (acc_sub asegs m (ix_Fr X + 32) 4); [exact ACC| lia| lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

End HB.

(** the apartness facts the hbuf's byte stores need (zs transports every chunk across them) and hb_close uses *)
Ltac hb_prep RT AF X Σ m XO HS HA :=
  let XFr := fresh "XFr" in let SRF := fresh "SRF" in let FSS := fresh "FSS" in let FSA := fresh "FSA" in let FSL := fresh "FSL" in let FRL := fresh "FRL" in
  let q := fresh "qo" in let l := fresh "lno" in let INq := fresh "INq" in let Q1 := fresh "Qo" in let Q2 := fresh "Qo" in
  let p := fresh "pi" in let k := fresh "ki" in let INp := fresh "INp" in let P1 := fresh "Pi" in let P2 := fresh "Pi" in
  pose proof (xo_fr _ XO) as XFr;
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, sh_apart in XFr;
  pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF; unfold SHB, K_HIGH_SHADOW_hi in SRF;
  pose proof (ix_fr_apart RT AF X Σ m XO HS HA) as (FSS & FSA & FSL & FRL);
  destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _);
  destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _);
  (* n = 0: the out room's home is a live chunk or a caller's frame slot *)
  destruct (ix_fr_apart_out RT AF X Σ m XO HS HA q l INq) as [? ?]; pose proof (FSL p k INp); pose proof (FRL p k INp).

(** OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.ma_close_common for a footprint that may hold the hbuf (Fr + 32, Fr + 36): every case keeps the
    fake frame's facts (hb_prep), ifake closes by ifake_munch_hb from the hbuf cell in context, CP by CP_agree_fr *)
Ltac hb_close_common RT AF X Σ m m1 MU WM XO HS HA intro_lemma frame_tac :=
  let SEPNI := fresh "SEPNI" in let SEPNO := fresh "SEPNO" in let XSEP := fresh "XSEP" in
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO];
  pose proof (xo_laysep _ XO) as XSEP;
  itr_groupsA MU WM;
  apply intro_lemma; ired;
  [ frame_tac
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
                                       XFr : 0x5fc840 <= ix_Fr X /\ _ |- _ => clear - XSt XLay XAs XNo XFr; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | eapply ifake_munch_hb; [eassumption| exact MU| exact WM| maW_cases; lia | eexists; eassumption ]
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells asegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
          | lazymatch goal with ZS : izs _ asegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        lazymatch goal with GA : rw_cells asegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end; try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption | lazymatch goal with GT : rw_cells asegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | assumption| assumption| assumption
                      | first [ assumption | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | assumption
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree_fr RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; left; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia]
            | right; right; clear - R; lia ] end
  | assumption ].

Ltac hb_close_imem RT AF m c :=
  lazymatch goal with |- IMEM ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  hb_close_common RT AF X Σ m m1 MU WM XO HS HA IMEM_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 8 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

Ltac hb_close_imemk RT AF m c :=
  lazymatch goal with |- IMEMK ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  hb_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMK_intro
    ltac:(idtac; lazymatch goal with |- iframeK _ ?r' _ => lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) ?cs |- _ =>
          lazymatch cs with context [il_NI _ + ir_next ?rr] =>
          exists (irset_next r' (ir_next rr)); do 7 eexists; split; [ired; repeat split; reflexivity | unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM] end end end)
  (* [B14         ] g-residue             7 junk lists at 1.4 B (as Z_infl_c_kitA's ma_close_imemk) *)
  end end.

(**             's exact close at B's IMEM (W5BR/AI/Zg_infl_a_osA hk_closeB, from A's W5AD/AI exlenA hk_close and
           's hgz_close), taken into the kit as is (          s4) with asegs for its bsegs: B's leave and the header
    loops read the frame's next, so the close is EXACT (no irset_next), with B's 8 junk slots. The caller has moved
    every group to m1, proved the fake frame as FAK2 and split XFr (XFr3 : Fr + 64 <= lo). hb_close_common's own
    failure at B (                   ) is not diagnosed; carriers close with this, as OS does. *)
Ltac hk_closeB RT AF X Σ m m1 MU WM XO HS HA FAK2 :=
  let gst := first [ assumption
                   | lazymatch goal with |- ?P _ _ _ _ => unfold P in *; ired; assumption end
                   | lazymatch goal with |- ?P _ => unfold P in *; ired; assumption end ] in
  apply IMEM_intro; ired;
  [ lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ =>
      do 8 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end
  | eapply isaved_munch; [eassumption| exact MU| exact WM
      | maW_cases; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
                                       XFr3 : ix_Fr X + 64 <= ix_lo X |- _ => clear - XSt XLay XAs XNo XFr3; lia end
      | lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt; lia end]
  | exact FAK2
  | eassumption
  | first [ lazymatch goal with ZS : rw_cells asegs m1 (il_S (ix_L X)) _ |- _ =>
              do 5 eexists; unfold izs_call_cells, izs_priv_cells;
              cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr ii_errmsg ii_imsgs nth Z.to_nat Pos.to_nat Z.ltb Z.sub]; ired; close_cells ZS end
          | lazymatch goal with ZS : izs _ asegs m1 (ix_L X) _ |- _ =>
              revert ZS; unfold izs, izs_call_cells, izs_priv_cells; ired; let Z' := fresh "ZS" in intros Z'; exact Z' end ]
  | constructor; ired; [ unfold isA, isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; ired;
                        try (lazymatch goal with EWB : is_window_blk _ = Some _ |- _ => rewrite EWB; cbn [Z_irep.win_addr] end);
                        lazymatch goal with GA : rw_cells asegs m1 (il_As (ix_L X)) _ |- _ => close_cells GA end;
                        try apply Z_infl_c_pure.le4_swrap32
                      | first [ assumption
                              | lazymatch goal with GT : isT asegs m1 _ _ |- _ =>
                                  let pd := fresh "padT" in let GTc := fresh "GTc" in destruct GT as (pd & GTc); exists pd; exact GTc end
                              | lazymatch goal with GT : rw_cells asegs m1 (il_As (ix_L X) + 7160) _ |- _ => eexists; unfold isT_cells; ired; close_cells GT end ]
                      | gst | gst | gst
                      | first [ gst | unfold iwin; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end ]
                      | gst
                      | first [ assumption | unfold ilay_okA in *; ired; lazymatch goal with EWB : is_window_blk _ = _ |- _ => rewrite EWB; assumption end | gst ] ]
  | assumption
  | assumption
  | unfold iout in *; first [ assumption | erewrite Z_infl_defs2.iout_bytes_ext; [eassumption| reflexivity] ]
  | assumption
  | lazymatch goal with CPA : agree_on (CP X) _ m |- _ =>
      apply (CP_agree_fr RT AF X Σ (ix_m0 X) m m1 _ XO HS HA CPA MU);
      let x := fresh "x" in let R := fresh "R" in
      maW_cases3 x R;
      first [ left; lazymatch goal with XSt : ix_lo X + _ <= _ /\ _ |- _ => clear - XSt R; lia end
            | right; left; unfold ix_W; cbn [outside]; let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in
              intros (O1 & O2 & O3 & _); first [apply O1; clear - R; lia| apply O2; clear - R; lia| apply O3; clear - R; lia]
            | right; right; clear - R; lia ] end
  | assumption ].
