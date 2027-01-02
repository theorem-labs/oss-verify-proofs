(*         (ZD composition, instances,           ): the instance of Defl6xApip.deflate_run6pg (deflate() at ANY gzhead,
   E15 W3 P) on the dsl plain image, the P twin of                 Defl6x_Tp.deflate_run6p_okgx with the block functions
   D6P has a run theorem for (stored: DeflStored6p_B, slow: DeflSlow6_11p with FBSAFE = fb_safe) and the empty contract
   (SAFE = False) for fast / huff / rle, which have no P walk yet; callee kits at ROM6p (CalleeKits6p). When a P run
   theorem for fast / huff / rle lands, its arm replaces the False here. CORE_NULL stays a premise (            's
   DU/Zd/ZdDeflGzU.deflate_core_g_null). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TrStored6p Memset6_runp Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_2p Defl6_3p Defl6_4p Defl6_5p Defl6_5bp Defl6_6p Defl6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p TrFlushBits6p TrAlign6p DeflSlow6_Mp DeflSlow6_11p TFB6_14p
  DeflStored6p_1 DeflStored6p_B Defl6p_calls Defl6xApip Defl6x_Tp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_T0.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the block functions' SAFE: stored's and slow's run theorems', False for the three with no P walk *)
Definition STS6xp (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflStored6p_B.stored_safe6p ds f.
Definition SLS6xp (ds : deflate_state) (f : Z) : Prop := DWF ds /\ DeflSlow6_Mp.slow_safe6p RefFlushBlk11.fb_safe ds f.

(** deflate()'s precondition for the instance (Defl6x_Tp.SAFEGxp) *)
Definition SAFEG6xp := Defl6x_Tp.SAFEGxp STS6xp (fun _ _ => False) SLS6xp (fun _ _ => False) (fun _ _ => False).

(** deflate_stored as deflate's callee (frame 240 <= DEFL_K6p - DEFL_FR6p = 336) *)
Lemma lz_arm6p_stored : forall RM SAFE, DeflStored6p_B.deflate_stored_run6p RM SAFE ->
  Defl6p_calls.lz_arm6p RM AddrP.f_deflate_stored deflate_stored SAFE.
Proof.
  intros RM SAFE H. exists DeflStored6p_1.DSTORED_FRAME6p.
  split; [unfold DeflStored6p_1.DSTORED_FRAME6p, DEFL_K6p, DEFL_FR6p; lia | exact H].
Qed.

(** a block function with the empty contract (SAFE = False) at any entry (D6U/Defl6u_5.a6u_none on P) *)
Lemma a6p_none : forall RM entry g, Defl6p_calls.lz_arm6p RM entry g (fun _ _ => False).
Proof.
  intros RM entry g. exists DSLOW_FRAME6. split; [unfold DSLOW_FRAME6, DEFL_K6p, DEFL_FR6p; lia|].
  unfold lz_contract6p. intros mem S p zp ds flush ra sp regs _ _ _ _ HS. exact (False_ind _ HS).
Qed.

(** deflate() at any gzhead on the dsl plain image, at the stored and slow strategies *)
Theorem deflate_run6pg_P6 : Defl6x_T0.CORE_NULL -> Defl6xApip.deflate_run6pg CalleeKits6p.ROM6p SAFEG6xp.
Proof.
  intros NULLG.
  exact (Defl6x_Tp.deflate_run6p_okgx NULLG CalleeKits6p.ROM6p STS6xp (fun _ _ => False) SLS6xp (fun _ _ => False)
           (fun _ _ => False) CalleeKits6p.memcpy_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
           (lz_arm6p_stored CalleeKits6p.ROM6p STS6xp
              (DeflStored6p_B.deflate_stored_run6p_ok CalleeKits6p.ROM6p CalleeKits6p.memcpy_run6p_ok
                 TrFlushBits6p.tr_flush_bits_run6p_ok CalleeKits6p.adler32_run6p_ok CalleeKits6p.rom_local6p_ok))
           (a6p_none _ _ _)
           (Defl6p_calls.lz_arm6p_slow CalleeKits6p.ROM6p SLS6xp
              (DeflSlow6_11p.deflate_slow_run6p_ok CalleeKits6p.ROM6p RefFlushBlk11.fb_safe CalleeKits6p.memcpy_run6p_ok
                 memset_run6p_ok CalleeKits6p.adler32_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
                 TFB6_14p.tr_flush_block_run6p_ok CalleeKits6p.rom_local6p_ok))
           (a6p_none _ _ _) (a6p_none _ _ _)
           CalleeKits6p.rom_local6p_ok memset_run6p_ok tr_stored_block_run6p_ok TrAlign6p.tr_align_run6p_ok).
Qed.
End FXG.
