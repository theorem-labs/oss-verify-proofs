(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflTab6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inflate.c's fixed tables (its static fixedtables.lenfix / distfix)
   in the dsl ASan image's read-only data hold the model's fixed codes (chk_rom by vm_compute; the twin of
   J6BA/IbRomL6a), and the code tables an arm decodes from: ctab6a v p is the address of codeptr p (the codes array
   at S + 1368, or a fixed table), with J6U/InflDec6's ctab6_cells over LMEMA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec SeqExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflTab6a () := KReplay.lz_vm "##/4K47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E17RomRead7chk_romC<!slT4D17b3DUA3Tr23D6A6Segs6a8s6a_segs!szdJ6A9InflCtx6a9IA_LENFIX!uhV3J6S7InflMem9ctab_byteC:!soT8ZlibSpec6zmodel6ZIface7arr_get!wm,7Numbers7BinNums1Z00!t>f<InflateState8lenfix_aC!y413Nat3mul!yk<3nat02!sEA1".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma ia_lenfix_chk : chk_rom s6a_segs IA_LENFIX (ctab_byte (arr_get lenfix_a)) (4 * 512) = true.
Proof. ltac2:(KReplay.run1z (kr_t_InflTab6a ()) [] "##E@p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg002jg004>g005Vg006_g0081g008OO2O1g009hg00:?S12Q!s%'g00:^O1!s$%S13Q!sB-!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%]3!#8P&!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$'2O4Q11O3do").
Qed.
Lemma ia_distfix_chk : chk_rom s6a_segs IA_DISTFIX (ctab_byte (arr_get distfix_a)) (4 * 32) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ia_fixed_ranges : RODA_LO <= IA_DISTFIX /\ IA_DISTFIX + 128 <= RODA_HI /\ RODA_LO <= IA_LENFIX
                        /\ IA_LENFIX + 2048 <= RODA_HI /\ IA_LENFIX mod 2 = 0 /\ IA_DISTFIX mod 2 = 0
                        /\ 0 < IA_LENFIX /\ 0 < IA_DISTFIX.
Proof.
  unfold IA_LENFIX, IA_DISTFIX, RODA_LO, RODA_HI.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.

Lemma ia_lenfix_cells : forall mem, roda_clear mem -> cells s6a_segs mem IA_LENFIX 4 4 512 (arr_get lenfix_a).
Proof.
  intros mem HM. pose proof ia_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  apply (rom_code_cells s6a_segs IA_LENFIX (arr_get lenfix_a) 512 mem ia_lenfix_chk);
    [| unfold IA_LENFIX; lia | unfold IA_LENFIX; lia].
  intros x Hx. apply HM. lia.
Qed.
Lemma ia_distfix_cells : forall mem, roda_clear mem -> cells s6a_segs mem IA_DISTFIX 4 4 32 (arr_get distfix_a).
Proof.
  intros mem HM. pose proof ia_fixed_ranges as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  apply (rom_code_cells s6a_segs IA_DISTFIX (arr_get distfix_a) 32 mem ia_distfix_chk);
    [| unfold IA_DISTFIX; lia | unfold IA_DISTFIX; lia].
  intros x Hx. apply HM. lia.
Qed.

(** the decode table at codeptr p *)
Definition ctab6a (v : icvA) (p : codeptr) : Z := codeptr_addr IA_LENFIX IA_DISTFIX (ca_S v) p.

Lemma ctab6a_cells : forall v w M p, LMEMA v w M -> InflDec6.cofs_ok p ->
  cells s6a_segs M (ctab6a v p) 4 4 (cext p) (cat (is_codes (w_s w)) p).
Proof.
  intros v w M p HM Hp. destruct p as [ofs| |]; cbn [ctab6a codeptr_addr cext cat InflDec6.cofs_ok] in *.
  - pose proof (cells_shift s6a_segs M (ca_S v + 1384) 4%nat 1444 (arr_get (is_codes (w_s w))) ofs (la_codes _ _ _ HM) Hp)
      as X.
    intros i Hi. exact (X i Hi).
  - apply ia_lenfix_cells. exact (la_rod _ _ _ HM).
  - apply ia_distfix_cells. exact (la_rod _ _ _ HM).
Qed.
End FXG.
