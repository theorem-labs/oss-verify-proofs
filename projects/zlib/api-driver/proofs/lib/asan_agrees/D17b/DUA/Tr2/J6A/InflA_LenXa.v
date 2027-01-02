(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    driver (unpadded) world, mechanical part: ivar_ref -> ivar_16 (4) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LenXa.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5 (g-residue,           ): the statements where LEN's slow path hands over to G5's distance
   half (LENEXT .. MATCH), the twins of J6U/InflA_Lenext3's lenext_nz / lenext_ztail. STATEMENTS ONLY.
   LEN's op dispatch stores extra := op & 15 and mode := LENEXT, loads t0 := &back and jumps into LENEXT's code past
   its entry: to +0x604 (LENEXT's NEEDBITS) when extra <> 0, else to +0x3428 (LENEXT's tail, which falls into DIST).
   The C locals are in their registers (LVARSA: s5 / s8 / s10 / s3 / t5) and LFIXA holds (t3 / t4 / t6 reloaded on
   the link path), but frame 496 still holds next from the arm's entry: LEN writes it back only at its own ends. So
   the memory relation is InflCtx6a r5's LMEMAN, LMEMA for some value of next in place of the walk's; ra and s11 are
   dead at both points (                  ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_LenS5a.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** the model's facts at LENEXT (J6U's lenext_facts / dist_facts, over NI / NO / WN) *)
Definition dist_factsA (NI NO WN : Z) (s : inflate_state) (c : icall) : Prop :=
  is_sane s = 1 /\ 3 <= is_length s <= 258 /\ - 2 ^ 31 <= is_back s < 2 ^ 31
  /\ 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s
  /\ arr_len (is_window s) = WN /\ (is_wsize s = 0 \/ is_wsize s = WN)
  /\ (forall i, 0 <= i < WN -> 0 <= arr_get (is_window s) i < 256)
  /\ CINV NI NO c
  /\ (exists ext, tab_ok DISTS (cat (is_codes s) (is_distcode s)) (is_distbits s) ext = true /\ ext <= cext (is_distcode s))
  /\ InflDec6.cofs_ok (is_distcode s).
Definition lenext_factsA (NI NO WN : Z) (s : inflate_state) (c : icall) : Prop :=
  3 <= is_length s /\ 0 <= is_extra s <= 15 /\ is_length s + Z.shiftl 1 (is_extra s) - 1 <= 258
  /\ dist_factsA NI NO WN s c.

Section W.
  Variable v : icvA.
  Local Abbreviation S := (ca_S v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** what both handover points have *)
  Definition LXREGA (w : iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMAN v w M /\ LXA v w /\ LFIXA v R /\ LVARSA v w R /\ cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3)
    /\ getr R 5 = zw (S + 7164).
End W.

Section Stmts.
  (** extra <> 0: from LENEXT's NEEDBITS (+0x604), a3 = extra *)
  Definition lenext_nzA : Prop :=
    forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
           (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode s = LENEXT -> lenext_factsA (ca_NI v) (ca_NO v) (ca_WN v) s c -> RINV (ca_NI v) (ca_NO v) r ->
      is_extra s <> 0 ->
      LXREGA v (mkW s c r) R M -> getr R 13 = zw (is_extra s) ->
      0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw ials_X) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) R' M' pc'
        /\ res_frameN v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) M'.

  (** extra = 0: from LENEXT's tail (+0x3428) *)
  Definition lenext_ztailA : Prop :=
    forall (v : icvA) (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
           (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      is_mode s = LENEXT -> lenext_factsA (ca_NI v) (ca_NO v) (ca_WN v) s c -> RINV (ca_NI v) (ca_NO v) r ->
      is_extra s = 0 ->
      LXREGA v (mkW s c r) R M ->
      0 <= ir_next r ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        mstepsF s6a_segs RNG (mkst R (zw ials_X0) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
        /\ arm_postA v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) R' M' pc'
        /\ res_frameN v (mkW s c r) M (arm_LENEXT ivar_16 (mkW s c r)) M'.
End Stmts.
End FXG.
