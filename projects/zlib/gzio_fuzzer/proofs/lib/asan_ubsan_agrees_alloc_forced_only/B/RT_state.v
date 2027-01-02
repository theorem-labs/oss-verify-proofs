(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/BgA/RT_state.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 216 of its 420 lines of code are new or changed and 21 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/A/RT_state.v of this fuzz target, with its module paths and addresses changed; 1 of its 420 lines of code is new or changed and 1 line of the source is left out. *)
                                                  
(* kreplay: replayed numerals moved to the unpatched link *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_prim_defs R_depot_defs R_fs_defs R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_state () := KReplay.lz_vm "##ERI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_state4rtsA00I47Corelib7Numbers7BinNums1Z00C!tJy6pot_okC56Stdlib6ZArith6BinInt1Z2le!sB<3mul!teuiface4MEMK!t&z:MCOST_PRIMK!w9+4Init5Logic2eq01!w5{rt_pot!t+z8chargeΣI!uN;0C!s@76eq_ind!xW=add!u%o2AS8AsanAcct7A_bytes!v1z2aw!uM=sub!xV{credi!xV{7CREDIT0!z}29Datatypes4list02I4!up&9micromega:ZM!s1';!v,%!te$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr05!sIE!xi-!#<O52!sD=8positive!sKI3!tYE!snH1!v?D3Op203K!wrA!{X=6option!zV8!u#2!uJF4!yi<8B!x7&!sH6!}^-CZ!sT$Checker_sou!zF?bool0!#5X=!sF$1!t@A=!t@0C!}6<4find!yT@!#>nz8pot_room".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition VMLIMIT : Z := 0x400000000.

Definition kUMap : Z := 0x40000.
Definition kFaCap : Z := 0x20000000.
Definition kUserCap : Z := 0xE0000000.

Definition QMAX_G : Z := 0x10000000.
Definition QMAX_L : Z := 0x100000.

Definition SEC_MAX : Z := 8192.

Definition CREDIT0 : Z := 2 ^ 37.
Definition E0_MAX : Z := 2 ^ 26.

Definition EAGER_MAX : Z := 2 ^ 31.
Definition AL0_MAX : Z := 0x95000000.
Definition USERWIN : Z := 2 ^ 31 + 2 ^ 20.
Definition PRIMWIN : Z := 2 ^ 28 + 2 ^ 17 + 2 ^ 26 + 16384.
Definition AMAIN_MAX : Z := 0x11000000 + 31 * PRIMWIN.
Definition VMNEED : Z := E0_MAX + AL0_MAX + AMAIN_MAX + EAGER_MAX.

Record layoutA : Type := mkLayoutA {
  l_sp0 : Z;
  l_top : Z;
  l_PRB : Z;
  l_SB : Z;
  l_PAB : Z;
  l_T : Z;
  l_TCX : Z;
  l_DTV : Z;
  l_FSB : Z;
  l_DNB : Z;
  l_SSB : Z;
  l_f0 : Z;
  l_tid : Z;
  l_maps0 : list (word * word);
  l_al0 : list (Z * Z);
  l_vsh : list byte
}.

Definition l_ACEIL (L : layoutA) : Z := l_sp0 L - STACK_WIN.
Definition l_ceil (L : layoutA) : Z := 2 ^ 47 - 8 * Z.of_nat (length (l_vsh L)).
Definition l_RIS (L : layoutA) : Z := l_SB L + 2 ^ 37.

Definition grant_ok (L : layoutA) (b n : Z) : Prop :=
  0 < b /\ b mod 4096 = 0 /\ b + n <= l_ACEIL L
  /\ (b + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= b)
  /\ (b + n <= 0x10000 \/ SEGTOP_A <= b).

Definition apart (b1 n1 b2 n2 : Z) : Prop := b1 + n1 <= b2 \/ b2 + n2 <= b1.

Definition startup_grants (L : layoutA) : list (Z * Z) :=
  [ (l_PRB L, 0x2000011000); (l_PAB L, 0x800000); (l_T L, 4096); (l_TCX L, 0x10000); (l_DTV L, 4096); (l_FSB L, 0xb09000);
    (l_DNB L, 0x100000); (l_SSB L, 0x800000) ].

Definition pairwise_apart (gs : list (Z * Z)) : Prop :=
  forall i j g1 g2, (i < j)%nat -> nth_error gs i = Some g1 -> nth_error gs j = Some g2 -> apart (fst g1) (snd g1) (fst g2) (snd g2).

Definition shadow_res : list (Z * Z) := [(0x7fff7000, 0x10000000); (0x8fff7000, 0x20000000000); (0x2008fff7000, 0xdfff0001000)].

Definition vpos (e : word * word) : bool := Z.ltb 0 (bv_unsigned (snd e)).
Definition maps0_ok (L : layoutA) : Prop :=
  Forall (fun g => In (Z_to_bv 64 (fst g), Z_to_bv 64 (snd g)) (l_maps0 L)) (startup_grants L ++ shadow_res)
  /\ Z.of_nat (length (l_maps0 L)) <= 64 /\ live_bytes (l_maps0 L) <= 2 ^ 45
  /\ Forall (fun e => 0 < bv_unsigned (snd e)) (l_maps0 L).

Definition layout_ok (L : layoutA) : Prop :=
  sp_window_lo <= l_sp0 L <= sp_window_hi /\ l_sp0 L mod 16 = 0
  /\ l_sp0 L - 0xa0 <= l_top L < l_sp0 L - 0xa0 + 4096 /\ l_top L mod 4096 = 0
  /\ grant_ok L (l_PRB L) 0x2000011000 /\ l_SB L mod 2 ^ 16 = 0 /\ l_PRB L <= l_SB L <= l_PRB L + 2 ^ 16
  /\ grant_ok L (l_PAB L) 0x800000 /\ grant_ok L (l_T L) 4096 /\ grant_ok L (l_TCX L) 0x10000
  /\ grant_ok L (l_DTV L) 4096 /\ grant_ok L (l_FSB L) 0xb09000 /\ grant_ok L (l_DNB L) 0x100000
  /\ grant_ok L (l_SSB L) 0x800000
  /\ apart (l_PRB L) 0x2000011000 (l_PAB L) 0x800000 /\ apart (l_PRB L) 0x2000011000 (l_T L) 4096
  /\ apart (l_PRB L) 0x2000011000 (l_TCX L) 0x10000 /\ apart (l_PRB L) 0x2000011000 (l_FSB L) 0xb09000
  /\ apart (l_PRB L) 0x2000011000 (l_DNB L) 0x100000 /\ apart (l_PRB L) 0x2000011000 (l_SSB L) 0x800000
  /\ apart (l_T L) 4096 (l_TCX L) 0x10000 /\ apart (l_T L) 4096 (l_FSB L) 0xb09000
  /\ apart (l_TCX L) 0x10000 (l_FSB L) 0xb09000 /\ apart (l_PAB L) 0x800000 (l_FSB L) 0xb09000
  /\ (l_f0 L = 2 \/ l_f0 L = 3) /\ 1 <= l_tid L < 2 ^ 31
  /\ A_wf (l_al0 L) /\ A_bytes (l_al0 L) <= AL0_MAX
  /\ apart (l_DNB L) 0x100000 (l_SSB L) 0x800000
  /\ maps0_ok L
  /\ pairwise_apart (startup_grants L).

Inductive ckst : Type :=
| CkIdle
| CkAlloc (n : Z)
| CkQuar (n : Z)
| CkBatch.

Record regst : Type := mkReg {
  r_muser : Z;
  r_mfa : Z;
  r_st : list ckst;
  r_fl : list Z
}.
Definition reg0 : regst := mkReg 0 0 [] [].

Record secst : Type := mkSec { s_mb : Z; s_n : Z; s_quar : bool }.

Definition pg_up (x : Z) : Z := ((x + 4095) / 4096) * 4096.
Definition pg_dn (x : Z) : Z := (x / 4096) * 4096.
Definition smsz (n : Z) : Z := pg_up (needed n + rz_size n) + 4096.

Definition batch : Type := (Z * list (Z * Z))%type.
Definition qn (b : batch) : Z := fold_right (fun e acc => snd e + acc) 0 (snd b).
Definition qsum (bs : list batch) : Z := fold_right (fun b acc => qn b + acc) 0 bs.
Definition qbytes (bs : list batch) : Z := qsum bs + 8192 * Z.of_nat (length bs).

Record fsst : Type := mkFs { fss_hint : Z; fss_flags : list Z }.
Definition fs0_init (c : Z) : fsst := mkFs 0 (repeat 0 (Z.to_nat (NF c))).

Definition PC_MALLOC : Z := 0x58d0c.
Definition PC_FREE : Z := 0x58bac.
Definition PC_CALLOC : Z := 0x572d8.

Definition T_MAIN : list (list Z) := traces_of [PC_MALLOC; PC_FREE; PC_CALLOC] SITE_TRACES.

Notation TR_MAX := 5%nat (only parsing).
Definition DEP_BK (h1 : Z) : list Z := bkt h1 :: map (fun tr => bkt (depot_hash tr)) T_MAIN.

Record rtsA : Type := mkRtsA {
  lay : layoutA;
  pr : Z -> regst;
  ca : Z -> list Z;
  ca_init : bool;
  sec : list secst;
  sec_nres : Z;
  aw : list (Z * Z);
  ql : list batch;
  qg : list batch;
  dep : depot;
  fs0 : fsst; fs2 : fsst; fs4 : fsst;
  ia_init : bool;
  credit : Z;
  live : list (Z * Z);
  frames : list (Z * nat)
}.

Definition rtA_live (Σ : rtsA) : list (Z * Z) := live Σ.
Definition rtA_frames (Σ : rtsA) : list (Z * nat) := frames Σ.
Definition rtA_sp0 (Σ : rtsA) : Z := l_sp0 (lay Σ).
Definition rtA_credit (Σ : rtsA) : Z := credit Σ.

Definition prim_uwin (SB c : Z) : Z * Z := (pg_dn (shad (rb SB c)), pg_up (shad (rb SB c + USERWIN))).
Definition prim_fwin (SB c : Z) : Z * Z := (pg_dn (shad (fa SB c)), pg_up (shad (rb SB c + 2 ^ 32))).
Fixpoint allow_prims (SB : Z) (k : nat) : list (Z * Z) :=
  match k with O => [] | S k' => prim_uwin SB (Z.of_nat k) :: prim_fwin SB (Z.of_nat k) :: allow_prims SB k' end.

Definition allow_main (L : layoutA) : list (Z * Z) :=
  (pg_dn (shad 0x10000), pg_up (shad SEGTOP_A))
  :: (pg_dn (shad (l_FSB L)), pg_up (shad (l_FSB L + 0xb09000)))
  :: (pg_dn (shad (l_ACEIL L)), pg_up (shad (2 ^ 47)))
  :: (l_SSB L, l_SSB L + 0x800000)
  :: allow_prims (l_SB L) 31.

Definition rtA_allow (Σ : rtsA) : list (Z * Z) := aw Σ ++ l_al0 (lay Σ) ++ allow_main (lay Σ).

Definition secmap (s : secst) : word * word := (Z_to_bv 64 (s_mb s), Z_to_bv 64 (smsz (s_n s))).
Definition rt_maps (Σ : rtsA) : list (word * word) := map secmap (rev (sec Σ)) ++ l_maps0 (lay Σ).

Fixpoint sum_cls (f : Z -> Z) (k : nat) : Z :=
  match k with O => 0 | S k' => f (Z.of_nat k) + sum_cls f k' end.
Definition rt_eager (Σ : rtsA) : Z :=
  sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31
  + fold_right (fun s acc => smsz (s_n s) + acc) 0 (sec Σ) + 8 * sec_nres Σ.

Definition p_abeg (SB c : Z) (i : nat) : Z := SB + c * 2 ^ 32 + Z.of_nat i * ClassSize c.
Definition p_ubeg (SB c : Z) (i : nat) (n : Z) : Z := p_abeg SB c i + rz_size n.
Definition s_ubeg (s : secst) : Z := s_mb s + 4096 + 2048.

Definition count_st (f : ckst -> bool) (l : list ckst) : nat := length (filter f l).
Definition is_alloc (s : ckst) : bool := match s with CkAlloc _ => true | _ => false end.
Definition is_quar (s : ckst) : bool := match s with CkQuar _ => true | _ => false end.
Definition is_batch (s : ckst) : bool := match s with CkBatch => true | _ => false end.
Definition is_idle (s : ckst) : bool := match s with CkIdle => true | _ => false end.

Definition reg_wf (c : Z) (r : regst) : Prop :=
  0 <= r_muser r <= kUserCap /\ r_muser r mod kUMap = 0
  /\ ClassSize c * Z.of_nat (length (r_st r)) <= r_muser r
  /\ r_muser r < ClassSize c * Z.of_nat (length (r_st r)) + ClassSize c
  /\ 0 <= r_mfa r <= kFaCap /\ r_mfa r mod kUMap = 0 /\ 4 * Z.of_nat (length (r_fl r)) <= r_mfa r
  /\ NoDup (r_fl r)
  /\ Forall (fun i => 0 <= i < Z.of_nat (length (r_st r)) /\ nth_error (r_st r) (Z.to_nat i) = Some CkIdle) (r_fl r)

  /\ Forall (fun st => match st with CkAlloc n | CkQuar n => 1 <= n /\ rz_size n + n <= ClassSize c /\ c = ClassID (needed n)
                                   | _ => True end) (r_st r)

  /\ ClassSize c * Z.of_nat (length (r_st r)) <= 2 ^ 31.

Definition regs_wf (Σ : rtsA) : Prop :=
  (forall c, 1 <= c <= 31 -> reg_wf c (pr Σ c)) /\ (forall c, (c < 1 \/ 31 < c) -> pr Σ c = reg0)

  /\ (forall c, 1 <= c <= 31 ->
        Z.of_nat (length (ca Σ c)) <= MaxCount c /\ NoDup (ca Σ c ++ r_fl (pr Σ c))
        /\ Forall (fun i => 0 <= i < Z.of_nat (length (r_st (pr Σ c)))
                            /\ nth_error (r_st (pr Σ c)) (Z.to_nat i) = Some CkIdle) (ca Σ c))
  /\ (ca_init Σ = false -> forall c, ca Σ c = [])

  /\ (forall c i, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some CkIdle -> In (Z.of_nat i) (ca Σ c ++ r_fl (pr Σ c)))

  /\ (ca_init Σ = false -> forall c, r_st (pr Σ c) = []).

Definition live_wf (Σ : rtsA) : Prop :=
  Z.of_nat (length (live Σ)) <= LIVE_MAX /\ NoDup (map fst (live Σ))
  /\ (forall p n, In (p, n) (live Σ) ->
        (exists c i, 1 <= c <= 31 /\ nth_error (r_st (pr Σ c)) i = Some (CkAlloc n) /\ p = p_ubeg (l_SB (lay Σ)) c i n)
        \/ (exists s, In s (sec Σ) /\ s_quar s = false /\ s_n s = n /\ p = s_ubeg s))
  /\ (forall c i n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkAlloc n) ->
        In (p_ubeg (l_SB (lay Σ)) c i n, n) (live Σ))
  /\ (forall s, In s (sec Σ) -> s_quar s = false -> In (s_ubeg s, s_n s) (live Σ)).

Definition sec_wf (Σ : rtsA) : Prop :=
  Z.of_nat (length (sec Σ)) <= SEC_MAX /\ (sec_nres Σ = 0 \/ sec_nres Σ = 0x4000)
  /\ (sec Σ <> [] -> sec_nres Σ = 0x4000)
  /\ Forall (fun s => 64513 <= s_n s <= 0x8000000 /\ grant_ok (lay Σ) (s_mb s) (smsz (s_n s))
                     /\ apart (s_mb s) (smsz (s_n s)) (l_PRB (lay Σ)) 0x2000011000
                     /\ apart (s_mb s) (smsz (s_n s)) (l_FSB (lay Σ)) 0xb09000
                     /\ Forall (fun g => apart (s_mb s) (smsz (s_n s)) (fst g) (snd g)) (startup_grants (lay Σ))) (sec Σ)
  /\ (forall k1 k2 s1 s2, nth_error (sec Σ) k1 = Some s1 -> nth_error (sec Σ) k2 = Some s2 -> k1 <> k2 ->
        apart (s_mb s1) (smsz (s_n s1)) (s_mb s2) (smsz (s_n s2)))

  /\ Forall (fun s => In (pg_dn (shad (s_mb s)), pg_up (shad (s_mb s + smsz (s_n s)))) (aw Σ)) (sec Σ).

Definition qents (Σ : rtsA) : list (Z * Z) := flat_map snd (ql Σ ++ qg Σ).

Definition qent_ok (Σ : rtsA) (e : Z * Z) : Prop :=
  (exists c i, 1 <= c <= 31 /\ nth_error (r_st (pr Σ c)) i = Some (CkQuar (snd e))
               /\ fst e = p_abeg (l_SB (lay Σ)) c i + rz_size (snd e) - 16)
  \/ (exists s, In s (sec Σ) /\ s_quar s = true /\ s_n s = snd e /\ fst e = s_mb s + 6128).

Definition quar_wf (Σ : rtsA) : Prop :=
  qbytes (ql Σ) <= QMAX_L + 0x10000 /\ qbytes (qg Σ) <= QMAX_G + 0x10000

  /\ Forall (fun b => exists i, nth_error (r_st (pr Σ 24)) i = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 i) (ql Σ ++ qg Σ)
  /\ NoDup (map fst (ql Σ ++ qg Σ))

  /\ Forall (fun b => (length (snd b) <= 1021)%nat) (ql Σ ++ qg Σ)
  /\ Forall (qent_ok Σ) (qents Σ) /\ NoDup (map fst (qents Σ))

  /\ (forall c i, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some CkBatch ->
        c = 24 /\ In (p_abeg (l_SB (lay Σ)) 24 i) (map fst (ql Σ ++ qg Σ))).

Definition fs_cls_wf (c : Z) (f : fsst) : Prop :=
  flags_ok c (fss_flags f) /\ 0 <= fss_hint f < 2 ^ 61 /\ Z.of_nat (nbusy (fss_flags f)) <= 16.
Definition fs_of (Σ : rtsA) (k : nat) : fsst := match k with 0%nat => fs0 Σ | 2%nat => fs2 Σ | _ => fs4 Σ end.
Definition fs_wf (Σ : rtsA) : Prop :=
  fs_cls_wf 0 (fs0 Σ) /\ fs_cls_wf 2 (fs2 Σ) /\ fs_cls_wf 1 (fs4 Σ)
  /\ Forall (fun fk => (snd fk = 0%nat \/ snd fk = 2%nat \/ snd fk = 1%nat)
                      /\ exists p, 0 <= p < NF (Z.of_nat (snd fk)) /\ fst fk = frame_addr (l_FSB (lay Σ)) (Z.of_nat (snd fk)) p
                                  /\ nth (Z.to_nat p) (fss_flags (fs_of Σ (snd fk))) 0 = 1) (frames Σ)
  /\ NoDup (frames Σ) /\ Z.of_nat (length (frames Σ)) <= 16

  /\ (forall k, (k = 0 \/ k = 2 \/ k = 1)%nat ->
        Z.of_nat (nbusy (fss_flags (fs_of Σ k))) = Z.of_nat (length (List.filter (fun fk => Nat.eqb (snd fk) k) (frames Σ))))
  /\ (forall k, (k = 0 \/ k = 2 \/ k = 1)%nat -> fss_hint (fs_of Σ k) <= 2 ^ 14 * (CREDIT0 - credit Σ)).

Definition secsum (Σ : rtsA) : Z := fold_right (fun s acc => smsz (s_n s) + acc) 0 (sec Σ).

Definition famax (r : regst) : Z := round_fa (4 * Z.of_nat (length (r_st r))).

Definition rt_pot (Σ : rtsA) : Z :=
  sum_cls (fun c => r_muser (pr Σ c) + famax (pr Σ c)) 31 + secsum Σ + 8 * sec_nres Σ + MCOST_PRIM * Z.of_nat (length (live Σ)).

Definition pot_ok (Σ : rtsA) : Prop := MEMK * (A_bytes (aw Σ) + rt_pot Σ) + credit Σ <= CREDIT0.

Definition pot_room (Σ : rtsA) : Prop := MEMK * (A_bytes (aw Σ) + rt_pot Σ + MCOST_PRIM) + credit Σ <= CREDIT0.

Definition fa_ok (Σ : rtsA) : Prop := forall c, 1 <= c <= 31 -> r_mfa (pr Σ c) <= famax (pr Σ c).

Definition chargeΣ (Σ : rtsA) (k : Z) : rtsA :=
  mkRtsA (lay Σ) (pr Σ) (ca Σ) (ca_init Σ) (sec Σ) (sec_nres Σ) (aw Σ) (ql Σ) (qg Σ) (dep Σ)
    (fs0 Σ) (fs2 Σ) (fs4 Σ) (ia_init Σ) (credit Σ - k) (live Σ) (frames Σ).

Definition budget_wf (Σ : rtsA) : Prop :=
  0 <= credit Σ /\ A_wf (aw Σ) /\ pot_ok Σ /\ fa_ok Σ.

Definition dep_inv (D : depot) : Prop :=
  List.NoDup (d_hs D) /\ (forall h, In h (d_hs D) -> h = hash_of (d_hs D) 1 \/ In h (map depot_hash T_MAIN))
  /\ 1 <= d_n D /\ d_tot D <= 6 * d_n D.

Definition rt_count (Σ : rtsA) : Prop :=
  (forall c i n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some (CkQuar n) ->
     In (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16, n) (qents Σ))
  /\ (forall s, In s (sec Σ) -> s_quar s = true -> In (s_mb s + 6128, s_n s) (qents Σ)).

Definition rt_wf0 (Σ : rtsA) : Prop :=
  layout_ok (lay Σ) /\ regs_wf Σ /\ live_wf Σ /\ sec_wf Σ /\ quar_wf Σ /\ fs_wf Σ /\ budget_wf Σ
  /\ depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ))
  /\ d_n (dep Σ) + 2 < 2 ^ 16 /\ d_tot (dep Σ) + 255 < 2 ^ 20 /\ dep_inv (dep Σ).

Definition rt_wf (Σ : rtsA) : Prop :=
  layout_ok (lay Σ) /\ regs_wf Σ /\ live_wf Σ /\ sec_wf Σ /\ quar_wf Σ /\ fs_wf Σ /\ budget_wf Σ
  /\ depot_ok (dep Σ) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (l_ACEIL (lay Σ))
  /\ d_n (dep Σ) + 2 < 2 ^ 16 /\ d_tot (dep Σ) + 255 < 2 ^ 20 /\ dep_inv (dep Σ) /\ rt_count Σ.

Lemma rt_wf_split : forall Σ, rt_wf Σ <-> rt_wf0 Σ /\ rt_count Σ.
Proof.
intros Σ. unfold rt_wf, rt_wf0. tauto.
Qed.

Lemma scl_mono : forall f g k, (forall c, 1 <= c <= Z.of_nat k -> f c <= g c) -> sum_cls f k <= sum_cls g k.
Proof.
intros f g k. induction k as [|k IH]; intros H; cbn [sum_cls]; [lia|].
assert (H1 : f (Z.of_nat (S k)) <= g (Z.of_nat (S k))) by (apply H; lia).
assert (H2 : sum_cls f k <= sum_cls g k) by (apply IH; intros c Hc; apply H; lia).
lia.
Qed.

Lemma scl_ext : forall f g k, (forall c, 1 <= c <= Z.of_nat k -> f c = g c) -> sum_cls f k = sum_cls g k.
Proof.
intros f g k. induction k as [|k IH]; intros H; cbn [sum_cls]; [reflexivity|].
rewrite (H (Z.of_nat (S k))) by lia. rewrite IH by (intros c Hc; apply H; lia). reflexivity.
Qed.

Lemma scl_nonneg : forall f k, (forall c, 1 <= c <= Z.of_nat k -> 0 <= f c) -> 0 <= sum_cls f k.
Proof.
intros f k. induction k as [|k IH]; intros H; cbn [sum_cls]; [lia|].
assert (H1 : 0 <= f (Z.of_nat (S k))) by (apply H; lia).
assert (H2 : 0 <= sum_cls f k) by (apply IH; intros c Hc; apply H; lia).
lia.
Qed.

Lemma scl_upd : forall f g k c, 1 <= c <= Z.of_nat k -> (forall c', 1 <= c' <= Z.of_nat k -> c' <> c -> g c' = f c') ->
  sum_cls g k = sum_cls f k + g c - f c.
Proof.
intros f g k. induction k as [|k IH]; intros c Hc H; cbn [sum_cls]; [lia|].
destruct (Z.eq_dec c (Z.of_nat (S k))) as [->|Hne].
- assert (E : sum_cls g k = sum_cls f k) by (apply scl_ext; intros c' Hc'; apply H; lia).
  lia.
- assert (E1 : g (Z.of_nat (S k)) = f (Z.of_nat (S k))) by (apply H; lia).
  assert (E2 : sum_cls g k = sum_cls f k + g c - f c) by (apply IH; [lia | intros c' Hc' Hne'; apply H; lia]).
  lia.
Qed.

Lemma round_fa_mono : forall x y, x <= y -> round_fa x <= round_fa y.
Proof.
intros x y H. unfold round_fa. pose proof (Z.div_le_mono (x + 0x3ffff) (y + 0x3ffff) 0x40000 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma famax_nonneg : forall r, 0 <= famax r.
Proof.
intros r. unfold famax. pose proof (Nat2Z.is_nonneg (length (r_st r))). pose proof (round_fa_ge (4 * Z.of_nat (length (r_st r))) ltac:(lia)). lia.
Qed.

Lemma smsz_pos : forall n, 1 <= n -> 0 < smsz n.
Proof.
intros n Hn. unfold smsz, pg_up, needed, rounded, rz_size.
pose proof (Z.pow_nonneg 2 (rz_log n) ltac:(lia)) as P.
lia.
Qed.

Lemma secsum_nonneg : forall Σ, sec_wf Σ -> 0 <= secsum Σ.
Proof.
intros Σ HS. unfold sec_wf in HS. destruct HS as (_ & _ & _ & HF & _).
unfold secsum. revert HF. generalize (sec Σ) as l. intros l.
induction l as [|s l IH]; intros HF; cbn [fold_right]; [lia|].
pose proof (Forall_inv HF) as Hs. pose proof (Forall_inv_tail HF) as Hl. cbv beta in Hs.
destruct Hs as [Hn _].
pose proof (smsz_pos (s_n s) ltac:(lia)) as P.
specialize (IH Hl). lia.
Qed.

Lemma reg_wf_muser : forall c r, 1 <= c <= 31 -> reg_wf c r -> 0 <= r_muser r /\ r_muser r + 2 ^ 16 <= USERWIN.
Proof.
intros c r Hc Hr. unfold reg_wf in Hr.
destruct Hr as (H1 & _ & H3 & H4 & _ & _ & _ & _ & _ & _ & H11).
pose proof (ClassSize_range c Hc) as [HC _].
set (P := ClassSize c * Z.of_nat (length (r_st r))) in *.
unfold USERWIN. split; lia.
Qed.

Lemma rt_pot_ext : forall Σ Σ', (forall c, 1 <= c <= 31 -> r_muser (pr Σ' c) = r_muser (pr Σ c) /\ length (r_st (pr Σ' c)) = length (r_st (pr Σ c))) ->
  sec Σ' = sec Σ -> sec_nres Σ' = sec_nres Σ -> length (live Σ') = length (live Σ) -> rt_pot Σ' = rt_pot Σ.
Proof.
intros Σ Σ' H Hs Hn Hl. unfold rt_pot, secsum. rewrite Hs, Hn, Hl.
assert (E : sum_cls (fun c => r_muser (pr Σ' c) + famax (pr Σ' c)) 31 = sum_cls (fun c => r_muser (pr Σ c) + famax (pr Σ c)) 31).
{ apply scl_ext. intros c Hc. simpl in Hc. cbv beta. destruct (H c ltac:(lia)) as [E1 E2]. unfold famax. rewrite E1, E2. reflexivity. }
rewrite E. reflexivity.
Qed.

Lemma fa_ok_ext : forall Σ Σ', (forall c, 1 <= c <= 31 -> r_mfa (pr Σ' c) <= r_mfa (pr Σ c) /\ length (r_st (pr Σ' c)) = length (r_st (pr Σ c))) ->
  fa_ok Σ -> fa_ok Σ'.
Proof.
intros Σ Σ' H Hf. unfold fa_ok in *. intros c Hc.
destruct (H c Hc) as [E1 E2]. specialize (Hf c Hc). unfold famax in *. rewrite E2. lia.
Qed.

Lemma rt_pot_one : forall Σ Σ' c, 1 <= c <= 31 -> sec Σ' = sec Σ -> sec_nres Σ' = sec_nres Σ -> length (live Σ') = length (live Σ) ->
  (forall c', 1 <= c' <= 31 -> c' <> c -> pr Σ' c' = pr Σ c') ->
  rt_pot Σ' = rt_pot Σ + (r_muser (pr Σ' c) + famax (pr Σ' c)) - (r_muser (pr Σ c) + famax (pr Σ c)).
Proof.
intros Σ Σ' c Hc Hs Hn Hl Hp. unfold rt_pot, secsum. rewrite Hs, Hn, Hl.
rewrite (scl_upd (fun c0 => r_muser (pr Σ c0) + famax (pr Σ c0)) (fun c0 => r_muser (pr Σ' c0) + famax (pr Σ' c0)) 31 c).
- cbv beta. ring.
- simpl. lia.
- intros c' Hc' Hne. cbv beta. simpl in Hc'. rewrite (Hp c' ltac:(lia) Hne). reflexivity.
Qed.

Lemma rt_eager_le_pot : forall Σ, fa_ok Σ -> rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ)) <= rt_pot Σ.
Proof.
intros Σ Hf. unfold rt_eager, rt_pot, secsum.
assert (E : sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31 <= sum_cls (fun c => r_muser (pr Σ c) + famax (pr Σ c)) 31).
{ apply scl_mono. intros c Hc. simpl in Hc. cbv beta. specialize (Hf c Hc). lia. }
unfold MCOST_PRIM. lia.
Qed.

Lemma rt_eager_nonneg : forall Σ, regs_wf Σ -> sec_wf Σ -> 0 <= rt_eager Σ.
Proof.
intros Σ HR HS. unfold rt_eager.
assert (E1 : 0 <= sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31).
{ apply scl_nonneg. intros c Hc. simpl in Hc. cbv beta. unfold regs_wf in HR. destruct HR as [HR _].
  pose proof (HR c Hc) as Hr. unfold reg_wf in Hr. destruct Hr as (H1 & _ & _ & _ & H5 & _). lia. }
pose proof (secsum_nonneg Σ HS) as E2. unfold secsum in E2.
unfold sec_wf in HS. destruct HS as (_ & Hn & _). lia.
Qed.

Lemma A_bytes_wf_nonneg : forall A, A_wf A -> 0 <= A_bytes A.
Proof.
intros A HA. unfold A_wf in HA.
induction HA as [|iv A' Hiv HA' IH]; cbn [A_bytes]; [lia|].
destruct Hiv as (H1 & _). lia.
Qed.

Lemma rt_eager_budget0 : forall Σ, regs_wf Σ -> sec_wf Σ -> budget_wf Σ ->
  MEMK * (A_bytes (aw Σ) + rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ))) + credit Σ <= CREDIT0.
Proof.
intros Σ HR HS HB. unfold budget_wf in HB. destruct HB as (Hc & HAw & Hp & Hf).
pose proof (rt_eager_le_pot Σ Hf) as E. unfold pot_ok in Hp.
unfold MEMK, MCOST_PRIM in *. lia.
Qed.

Lemma eager_max0 : forall Σ, regs_wf Σ -> sec_wf Σ -> budget_wf Σ ->
  A_bytes (aw Σ) + rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ)) <= EAGER_MAX /\ secsum Σ <= EAGER_MAX /\ 0 <= rt_eager Σ.
Proof.
intros Σ HR HS HB.
pose proof (rt_eager_budget0 Σ HR HS HB) as E. pose proof (rt_eager_nonneg Σ HR HS) as E0.
assert (Es : secsum Σ <= rt_eager Σ).
{ unfold rt_eager, secsum.
  assert (E3 : 0 <= sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31).
  { apply scl_nonneg. intros c Hc'. simpl in Hc'. cbv beta. unfold regs_wf in HR. destruct HR as [HR _].
    pose proof (HR c Hc') as Hr. unfold reg_wf in Hr. destruct Hr as (H1 & _ & _ & _ & H5 & _). lia. }
  unfold sec_wf in HS. destruct HS as (_ & Hn & _). lia. }
unfold budget_wf in HB. destruct HB as (Hc & HAw & _ & _). pose proof (A_bytes_wf_nonneg _ HAw) as EA.
assert (EL : 0 <= Z.of_nat (length (live Σ))) by lia.
unfold MEMK, EAGER_MAX, CREDIT0, MCOST_PRIM in *.
split; [lia | split; lia].
Qed.

Lemma aw_credit0 : forall Σ, regs_wf Σ -> sec_wf Σ -> budget_wf Σ -> A_bytes (aw Σ) + credit Σ <= CREDIT0 /\ A_bytes (aw Σ) <= CREDIT0.
Proof.
intros Σ HR HS HB.
pose proof (rt_eager_budget0 Σ HR HS HB) as E. pose proof (rt_eager_nonneg Σ HR HS) as E0.
unfold budget_wf in HB. destruct HB as (Hc & HAw & _ & _). pose proof (A_bytes_wf_nonneg _ HAw) as EA.
assert (EL : 0 <= Z.of_nat (length (live Σ))) by lia.
unfold MEMK, MCOST_PRIM in *.
split; lia.
Qed.

Lemma rt_wf0_eager : forall Σ, rt_wf0 Σ -> A_bytes (aw Σ) + rt_eager Σ + MCOST_PRIM * Z.of_nat (length (live Σ)) <= EAGER_MAX.
Proof.
intros Σ H. unfold rt_wf0 in H. destruct H as (_ & HR & _ & HS & _ & _ & HB & _).
exact (proj1 (eager_max0 Σ HR HS HB)).
Qed.


Lemma pot_room_charge : forall Σ k, pot_ok Σ -> MEMK * MCOST_PRIM <= k -> pot_room (chargeΣ Σ k).
Proof.
ltac2:(KReplay.run1z (kr_t_RT_state ()) [] "##98p%1p'2g0000g001NS1!s-$lf1O1g003JS1!s-$fS12g004CS13g005_S14O2f1O2g007AS15Q!s`$7[S16g0099S17f3f2O2S18O1S19!sQ$:YS1:Q10Q16f3O1Q19O3g00;3!s:&4O1!s0$1g00;OS1;Q12Q13Q1;Q1;g00;lS1<g00=LS1=f5O1O1S1>f0O2Q14O2!t2$>fS1?g00?CS1@f5O1f!s@'@aS1AO2i201zpB0120!t;$!s%0g00B@g00B`S1Bg00CLg00D8S1C!sC%DaS1D!s1%EJS1EQ1Eg00EiS1FO1O1O2Q!sP$Q!sK$Q1EQ!s>$2!s6'FO2O3!uj$FH!tb$G4Q1BO1!s9$GT!s2$g00H4S1G!sW$G!t:%HRS1HQ10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g00I0Q10O1O4O4g00IN!s4$g00IlS1Ig00JPS1J!s;'K;S1Kg00KZS1LQ1Lg00L:S1Mg00LZS1NQ!sQ&Q1KQ!sG$Q!sB$M>S1O!tn%MiS1P!s1%NL!s-&og00OMS1QQ!s%1g00P2S1R!x+%S!vU$!s$$S1TO2S1Ug00PWS1V!sn%Q:S1WQ!sU$2S1X!vH$Q_S1YQ!sH$Q1W!s}$!su$O2S1Z!uh$RFS1[O7g00RfS1\Q1LO1Q1I!u@7Q!uW9Q!uR'SHS1]!t8$P!s+$UQ!s5&!tM%RO2!s1'!tU&2O3S1^O3!s='SO2S1_O3Q!u&,QQ!uJ'!u&$`O4Q1[O7Q!tx+!ta>Q!t\9^Q1X!yr&Sk!s8$_Q1ZO3!tF&!t1'O8O8g00T!t/-M!zH$U0f0f2Q15g00UbS1ag00VBS1bO2Q1:Q!s6%bf0f2O2Q1bO3dg00WN!vB%Wmf1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!}D$4i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9!uq$!s%21Q12Q1Tf2O2f4O2!s7$!#3b$TQ1;f1f2O!sA&f6!sE4Q1;f2f3!sF%O2Q1?f5!}2$2f7O2pB1000!s++124!s+$5!s+$6!s+$7!s+$8!s+$9f0Q1Af4Q!#4J$Q14Q16!s0%>!t4$8i2:7__arith!vC$:!t]-!#5`%Q1<Q1=f4O1O1!#65%!#5X'Q1?Q1@f4O1f3!s6%AO2eQ16Q17f4!s:$1f0O6i2;1H!t/$;g00XKQ18O1ei2<2Hk!vg$<i2=2Hp!s2$=i2>1!s=%>i2?2Σ!s2$?o").
Qed.

Lemma rt_wf0_charge : forall Σ k, rt_wf0 Σ -> 0 <= k <= credit Σ -> rt_wf0 (chargeΣ Σ k).
Proof.
intros Σ k H Hk. unfold rt_wf0 in *.
destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11).
refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj _ (conj _ (conj H8 (conj H9 (conj H10 H11)))))))))).
- unfold fs_wf in *. destruct H6 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 _))))))).
  intros k' Hk'. specialize (F8 k' Hk').
  change (fs_of (chargeΣ Σ k) k') with (fs_of Σ k'). change (credit (chargeΣ Σ k)) with (credit Σ - k).
  lia.
- unfold budget_wf in *. destruct H7 as (B1 & B2 & B3 & B4).
  refine (conj _ (conj B2 (conj _ B4))).
  + change (credit (chargeΣ Σ k)) with (credit Σ - k). lia.
  + unfold pot_ok in *. change (credit (chargeΣ Σ k)) with (credit Σ - k). change (aw (chargeΣ Σ k)) with (aw Σ).
    replace (rt_pot (chargeΣ Σ k)) with (rt_pot Σ) by reflexivity.
    unfold MEMK in *. lia.
Qed.

Lemma rt_wf_charge : forall Σ k, rt_wf Σ -> 0 <= k <= credit Σ -> rt_wf (chargeΣ Σ k).
Proof.
intros Σ k H Hk. apply (proj2 (rt_wf_split (chargeΣ Σ k))).
destruct (proj1 (rt_wf_split Σ) H) as [H0 Hc].
split; [exact (rt_wf0_charge Σ k H0 Hk) | exact Hc].
Qed.
