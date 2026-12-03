(*            (E24b,        ): J6U/If6_5I's leg statements over any fixed tables (Context {LFX DFX : Z} in
   their LC / DC); the same names, so a file importing this after J6U/If6_5I states its legs at LFX / DFX. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflRod6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InffastCtx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import IfSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IfSpec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import If6_5I.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)

Section Stmts.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {LFX DFX : Z}.
Local Notation X := (ffx_of s c r).
Local Notation ON := (arr_len (ic_outbuf c)).
Local Notation WN := (arr_len (is_window s)).
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation KR := (@KREGS6 sp ZP S I0 P0 WB X (is_lenbits s) (is_distbits s) LC DC).
Local Notation MEMI := (@MEMINV s6u_segs mem sp (arr_len (ic_outbuf c)) ZP S P0).

(* [comment removed for export] *)
Definition wlegA_stmt : Prop :=
  forall SV m f (n : nat) wi regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin wi ->
    getr regs 6 = zw (WB + wi) -> getr regs 29 = zw (WB + wi) ->
    getr regs 22 = zw (P0 + f_out f) -> getr regs 7 = zw (P0 + f_out f) -> getr regs 5 = zw (P0 + f_out f + 1) ->
    getr regs 1 = zw (Z.of_nat n) ->
    (1 <= n)%nat -> Z.of_nat n < 2 ^ 17 -> 0 <= wi -> wi + Z.of_nat n <= WN -> x_beg X <= f_out f -> f_out f + Z.of_nat n <= ON ->
    let f' := cpn X n f in
    exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x438)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x46c)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f')
     /\ getr R 22 = zw (P0 + f_out f') /\ getr R 13 = zw (P0 + f_out f') /\ getr R 9 = zw (P0 + f_out f')
     /\ getr R 6 = zw (WB + wi + Z.of_nat n)
     /\ (forall k, reg_in k [1; 5; 6; 7; 9; 13; 22; 29]%bv = false -> getr R k = getr regs k).

(* [comment removed for export] *)
Definition wlegB_stmt (hd : word) : Prop :=
  forall SV m f (n : nat) wi regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin wi ->
    getr regs 6 = zw (WB + wi) -> getr regs 29 = zw (WB + wi) ->
    getr regs 22 = zw (P0 + f_out f) -> getr regs 13 = zw (P0 + f_out f) -> getr regs 5 = zw (Z.of_nat n) ->
    (1 <= n)%nat -> Z.of_nat n < 2 ^ 17 -> 0 <= wi -> wi + Z.of_nat n <= WN -> x_beg X <= f_out f -> f_out f + Z.of_nat n <= ON ->
    let f' := cpn X n f in
    exists R m', msteps s6u_segs (mkst regs hd m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f')
     /\ getr R 22 = zw (P0 + f_out f') /\ getr R 13 = zw (P0 + f_out f') /\ getr R 1 = zw (P0 + f_out f')
     /\ getr R 6 = zw (WB + wi + Z.of_nat n)
     /\ (forall k, reg_in k [1; 5; 6; 7; 13; 22; 29]%bv = false -> getr R k = getr regs k).

(* [comment removed for export] *)
Definition wleg2_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) -> f_from f = FWin 0 ->
    getr regs 5 = zw WB -> getr regs 7 = zw WB ->
    getr regs 13 = zw (P0 + f_out f) -> getr regs 9 = zw (P0 + f_out f) -> getr regs 29 = zw (x_wnext X) ->
    1 <= x_wnext X -> x_wnext X <= WN -> x_beg X <= f_out f -> f_out f + x_wnext X <= ON ->
    let f' := cpn X (Z.to_nat (x_wnext X)) f in
    exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x480)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x4ac)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f')
     /\ getr R 13 = zw (P0 + f_out f') /\ getr R 1 = zw (P0 + f_out f') /\ getr R 9 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [1; 5; 6; 7; 9; 13; 29]%bv = false -> getr R k = getr regs k).

(* [comment removed for export] *)
Definition w3_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) ->
    getr regs 29 = zw (faddr WB P0 (f_from f)) -> getr regs 1 = zw (P0 + f_out f) -> getr regs 27 = zw (f_len f) ->
    0 <= f_len f < 2 ^ 17 -> x_beg X <= f_out f -> f_out f + f_len f <= ON -> srcn_ok WN (f_out f) (f_from f) (f_len f) ->
    let f' := copy_tail X (copy_while3 X f) in
    exists R m', msteps s6u_segs (mkst regs (if f_len f <? 3 then ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x664)) : word)) m s6u_rom)
                        (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 22 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [1; 5; 6; 7; 9; 13; 22; 23; 27; 29]%bv = false -> getr R k = getr regs k)
     /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.

(* [comment removed for export] *)
Definition w3A_stmt : Prop :=
  forall m a o len regs,
    KR regs -> getr regs 29 = zw a -> getr regs 22 = zw o -> getr regs 27 = zw len -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
    exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x658)) : word) m s6u_rom)
                (mkst R (if len <? 3 then ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x664)) : word)) m s6u_rom)
     /\ KR R /\ getr R 29 = zw a /\ getr R 1 = zw o /\ (forall k, reg_in k [1; 13]%bv = false -> getr R k = getr regs k).

(* [comment removed for export] *)
Definition w3B_stmt : Prop :=
  forall SV m ob o len regs,
    KR regs -> MEMI SV m ob -> In (40, 8%nat, WB) SV ->
    getr regs 13 = zw o -> getr regs 27 = zw len -> 0 <= len < 2 ^ 17 -> 0 <= o < 2 ^ 63 ->
    exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x71c)) : word) m s6u_rom)
                (mkst R (if len <? 3 then ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x664)) : word)) m s6u_rom)
     /\ KR R /\ getr R 29 = zw WB /\ getr R 1 = zw o /\ (forall k, reg_in k [1; 13; 29]%bv = false -> getr R k = getr regs k).

(* [comment removed for export] *)
Definition w3J_stmt : Prop :=
  forall m dist fout len regs,
    KR regs -> getr regs 13 = zw (P0 + fout) -> getr regs 1 = zw (P0 + fout) -> getr regs 23 = zw dist -> getr regs 27 = zw len ->
    0 <= len < 2 ^ 17 -> 1 <= dist < 2 ^ 17 -> 0 <= fout <= ON ->
    dist <= fout ->   (* [comment removed for export] *)
    exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x644)) : word) m s6u_rom)
                (mkst R (if len <? 3 then ((waddr! (AddrU.f_inflate_fast + 0x6dc)) : word) else ((waddr! (AddrU.f_inflate_fast + 0x664)) : word)) m s6u_rom)
     /\ KR R /\ getr R 29 = zw (P0 + fout - dist) /\ getr R 1 = zw (P0 + fout) /\ (forall k, reg_in k [13; 29]%bv = false -> getr R k = getr regs k).

(* [comment removed for export] *)
Definition do3_stmt : Prop :=
  forall SV m f regs,
    KR regs -> MEMI SV m (f_ob f) ->
    getr regs 22 = zw (P0 + f_out f) -> getr regs 29 = zw (P0 + f_out f - f_dist f) -> getr regs 5 = zw 0 -> getr regs 27 = zw (f_len f) ->
    3 <= f_len f < 2 ^ 17 -> 1 <= f_dist f < 2 ^ 17 -> f_dist f <= f_out f -> x_beg X <= f_out f -> f_out f + f_len f <= ON ->
    let f' := copy_tail X (copy_do3 X (fset_from f (FOut (f_out f - f_dist f)))) in
    exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_inflate_fast + 0x4d4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_inflate_fast + 0x234)) : word) m' s6u_rom)
     /\ KR R /\ MEMI SV m' (f_ob f') /\ getr R 22 = zw (P0 + f_out f')
     /\ (forall k, reg_in k [5; 6; 7; 9; 13; 22; 23; 27]%bv = false -> getr R k = getr regs k)
     /\ f_in f' = f_in f /\ f_hold f' = f_hold f /\ f_bits f' = f_bits f /\ f_out f' = f_out f + f_len f /\ f_dist f' = f_dist f.
End Stmts.
End FXG.
