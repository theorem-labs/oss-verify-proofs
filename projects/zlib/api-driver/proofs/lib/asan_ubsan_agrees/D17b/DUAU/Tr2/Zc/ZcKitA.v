(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zc/ZcKitA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 compress2_z, compress2, compress, deflateInit_, deflateInit2_ and deflateEnd are
   EQUAL up to addresses to the 11-15 Both asan-ubsan build's (1064 / 132 / 136 / 28 / 2276 / 980 bytes, the same
   instruction counts; their 12 differing instructions are low halves of PC-relative pairs that name the same symbol +
   offset on both: the shadow .got slot, the stack-use-after-return flag's .got slot, z_errmsg's .got slot, zcalloc,
   zcfree, the frame description string and the version string (both STR-EQUAL), and one .rodata constant whose loaded
   value is equal); deflate and its block functions likewise (D6A/DeflApiF6a's header). __asan_memset is the runtime
   contract (Hypothesis AMEMSET), the stack-malloc call goes through J6BA/IbRt6a / IbStk6a (          /          ).
   Retarget: no image literal (retarget_r5 made no change). Statements and proofs as the 11-15 text. *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ZC on ASan, W1;          ): the compress2 / compress / uncompress2 walks' kit: the 160-byte save
   area below the entry sp with sp realigned to 32 ([fz_of]), the cell reads and the store-chain tactic. g-residue's
   J6BA/IbLib6a / IbCtx6a lemmas, copied (their files carry inflateBack's frame and a non-Local Zify override). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the save area: 160 bytes below the entry sp, then sp realigned down to 32 *)
Definition ZC_SAVE : Z := 160.
Definition fz_of (sp : Z) : Z := Z.land (sp - ZC_SAVE) (-32).

Lemma fz_of_eq : forall sp, fz_of sp = (sp - ZC_SAVE) / 32 * 32.
Proof.
  intros sp. unfold fz_of. change (-32) with (Z.lnot (Z.ones 5)).
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma fz_of_bounds : forall sp, sp - ZC_SAVE - 31 <= fz_of sp <= sp - ZC_SAVE /\ fz_of sp mod 32 = 0.
Proof.
  intros sp. rewrite fz_of_eq. pose proof (Z.div_mod (sp - ZC_SAVE) 32 ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound (sp - ZC_SAVE) 32 ltac:(lia)) as B.
  split; [lia|]. apply Z.mod_mul. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** reading cells *)
Lemma zc_cell_read8 : forall mem a v e, cell s6a_segs mem a 8 v -> 0 <= v < 2 ^ 64 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 8 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 8) with 64. lia.
Qed.
Lemma zc_cell_read4 : forall mem a v e, cell s6a_segs mem a 4 v -> 0 <= v < 2 ^ 32 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 4) with 32. lia.
Qed.
Lemma zc_cell_read1 : forall mem a v e, cell s6a_segs mem a 1 v -> 0 <= v < 2 ^ 8 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 1 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 1) with 8. lia.
Qed.

(** a cell written at the top of a store chain *)
Lemma zc_cell_ws : forall (M : word -> option byte) a b (w : nat) v' v, b = a -> v' = v -> 0 <= a ->
  a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v' v -> -> Ha Hw. apply cell_write_same; assumption. Qed.

End FXG.

(* down a store chain to the write of the cell (or to a premise) *)
Ltac zc_cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply zc_cell_ws; [lia | first [reflexivity | lia] | lia | lia]
            | apply cell_write_other; [zc_cthru | lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; lia] ]
  | |- cell _ _ _ _ _ => assumption
  end.
