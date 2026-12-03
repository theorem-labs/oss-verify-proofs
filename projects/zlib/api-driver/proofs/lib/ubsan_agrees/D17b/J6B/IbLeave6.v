(* E24b, IbLeave6 (       ): inflateBack's inf_leave (        , Exits): out() of the window's written part when
   left < wsize, the Z_BUF_ERROR override, strm->next_in / avail_in, the callee-saved restores and ret. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCb6 IbCtx6.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(** inf_leave's head when left < wsize: up to out()'s entry (a0 = out_desc, a1 = window, a2 = wsize - left) *)
Definition ilv_C : cfg := CFG [] [] [ELit AddrU.f_ib_out] [AddrU.f_ib_out] [].

Lemma leave_head_out : forall (M : word -> option byte) (R : bvmap 5 word) (FR S W CP have left ws : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 20 = zw left -> getr R 10 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < W < 2 ^ 63 -> 0 < CP < 2 ^ 63 ->
  0 <= left < ws -> ws < 2 ^ 31 -> 0 <= have < 2 ^ 31 ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (S + 88) 8 W -> cell s6u_segs M (FR + 80) 8 CP ->
  cell s6u_segs M (FR + 88) 8 AddrU.f_ib_out ->
  exists R', msteps s6u_segs (mkst R (zw pcb_leave) M s6u_rom) (mkst R' (zw AddrU.f_ib_out) M s6u_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw W /\ getr R' 12 = zw (ws - left)
    /\ getr R' 1 = zw (addr! (AddrU.f_inflateBack + 0x1188)) /\ getr R' 8 = zw have
    /\ (forall q, reg_in q [1; 8; 10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S W CP have left ws H2 H26 H19 H10 HFR HFRa HS HSa HW HCP Hl Hws Hh Cws CW CCP COUT.
  unfold pcb_leave. symex_pc_lit.
  symex s6u_segs ilv_C 20%nat [false] [RVal (EVar 36%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (ELit AddrU.f_ib_out)]
    [(2, EVar 32%nat); (19, EVar 33%nat); (20, EVar 37%nat); (10, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^31); (38%nat, 2^31)]
    NoRegions [FR; S; W; CP; ws; left; have] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1168))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity| exact Hfr].
Qed.

(** inf_leave's tail from out()'s return (0x11c0; a0 = out's answer, s2 = (ret = Z_STREAM_END), s7 = ret,
    s0 = have): the Z_BUF_ERROR override, strm->next_in / avail_in, the restores, ret *)
Definition ilt_C : cfg := CFG [] [] [EVar 40%nat] [] [].

Lemma land_m2_even : forall x, x mod 2 = 0 -> Z.land x (-2) = x.
Proof.
  intros x Hx. change (-2) with (Z.lnot (Z.ones 1)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  pose proof (Z.div_mod x 2 ltac:(lia)). lia.
Qed.

Local Ltac tside :=
  first [ side
        | rewrite Z.pow_0_r, Z.mod_1_r; reflexivity
        | f_equal; apply land_m2_even; assumption ].

(* the 13 saved values, in the restore order (ra, s0 .. s11): symex vars 40 .. 52; a0v = out's answer, s2v = s2 *)
Local Ltac tail_run dirs a0v pv ms R' HR Hfr Hms :=
  symex s6u_segs ilt_C 40%nat dirs
    [RVal (EVar 34%nat); RVal (EVar 33%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
     RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat);
     RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EVar 51%nat); RVal (EVar 52%nat)]
    [(2, EVar 32%nat); (10, ELit a0v); (18, EVar 37%nat); (26, EVar 38%nat); (8, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (36%nat, 2^31); (37%nat, 2); (38%nat, 2^64); (40%nat, 2^64);
     (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64); (44%nat, 2^64); (45%nat, 2^64); (46%nat, 2^64); (47%nat, 2^64);
     (48%nat, 2^64); (49%nat, 2^64); (50%nat, 2^64); (51%nat, 2^64); (52%nat, 2^64)]
    NoRegions pv NoVals F0 F0' ms R' HR Hfr Hms.

Lemma leave_tail : forall (M : word -> option byte) (R : bvmap 5 word) (FR ZP nx have rcu s2 a : Z)
                                (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z),
  getr R 2 = zw FR -> getr R 10 = zw a -> getr R 18 = zw s2 -> getr R 26 = zw rcu -> getr R 8 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 -> (ZP + 12 <= FR \/ FR + 256 <= ZP) ->
  (a = 0 \/ a = 1) -> (s2 = 0 \/ s2 = 1) ->
  0 <= rcu < 2 ^ 64 -> 0 <= have < 2 ^ 31 -> 0 <= nx < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 ->
  0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 -> 0 <= v18 < 2 ^ 64 -> 0 <= v19 < 2 ^ 64 -> 0 <= v20 < 2 ^ 64 ->
  0 <= v21 < 2 ^ 64 -> 0 <= v22 < 2 ^ 64 -> 0 <= v23 < 2 ^ 64 -> 0 <= v24 < 2 ^ 64 -> 0 <= v25 < 2 ^ 64 ->
  0 <= v26 < 2 ^ 64 -> 0 <= v27 < 2 ^ 64 ->
  cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M (FR + 72) 8 ZP ->
  cell s6u_segs M (FR + 248) 8 v1 -> cell s6u_segs M (FR + 240) 8 v8 -> cell s6u_segs M (FR + 232) 8 v9 ->
  cell s6u_segs M (FR + 224) 8 v18 -> cell s6u_segs M (FR + 216) 8 v19 -> cell s6u_segs M (FR + 208) 8 v20 ->
  cell s6u_segs M (FR + 200) 8 v21 -> cell s6u_segs M (FR + 192) 8 v22 -> cell s6u_segs M (FR + 184) 8 v23 ->
  cell s6u_segs M (FR + 176) 8 v24 -> cell s6u_segs M (FR + 168) 8 v25 -> cell s6u_segs M (FR + 160) 8 v26 ->
  cell s6u_segs M (FR + 152) 8 v27 ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1188))) M s6u_rom)
                (mkst R' (zw v1) (wbytes (wbytes M (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have)) s6u_rom)
    /\ getr R' 10 = zw (if (a =? 1) && (s2 =? 1) then -5 else rcu) /\ getr R' 2 = zw (FR + 256)
    /\ getr R' 1 = zw v1 /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9 /\ getr R' 18 = zw v18 /\ getr R' 19 = zw v19
    /\ getr R' 20 = zw v20 /\ getr R' 21 = zw v21 /\ getr R' 22 = zw v22 /\ getr R' 23 = zw v23 /\ getr R' 24 = zw v24
    /\ getr R' 25 = zw v25 /\ getr R' 26 = zw v26 /\ getr R' 27 = zw v27
    /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 12; 18; 20; 21; 22; 23; 26; 25; 27; 19; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR ZP nx have rcu s2 a v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 H2 H10 H18 H23 H8
    HFR HFRa HZP HZPa HZF Ha Hs2 Hrc Hh Hnx Hra Hra2 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27
    Cnx CZP C1 C8 C9 C18 C19 C20 C21 C22 C23 C24 C25 C26 C27 WZ.
  symex_pc_lit.
  destruct Ha as [-> | ->]; destruct Hs2 as [-> | ->]; cbn [Z.eqb andb Pos.eqb].
  (*                        (        speed list;     ; proof-only): the four walks as four sentences (were one, 4.6 s u),
     the last goal first so the earlier goals keep their numbers *)
  4: tail_run [false] 1 [FR; ZP; nx; 0; have; 1; rcu; 0; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27]
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1188))) M s6u_rom) R' HR Hfr Hms.
  3: tail_run [true] 1 [FR; ZP; nx; 0; have; 0; rcu; 0; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27]
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1188))) M s6u_rom) R' HR Hfr Hms.
  2: tail_run [true] 0 [FR; ZP; nx; 0; have; 1; rcu; 0; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27]
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1188))) M s6u_rom) R' HR Hfr Hms.
  1: tail_run [true] 0 [FR; ZP; nx; 0; have; 0; rcu; 0; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27]
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1188))) M s6u_rom) R' HR Hfr Hms.
  all: try tside.
  all: exists R'; split; [exact Hms|].
  all: split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (2%bv : reg) as A; rewrite A; reflexivity|].
  all: repeat (split; [lazymatch goal with |- getr _ ?k = _ => symex_reg HR (k : reg) as A; rewrite A; reflexivity end|]).
  (*                    the statement's clobber list is the same set in the 1.4 register order *)
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** inf_leave when left >= wsize (nothing written to the window): no out(); a0 = ret unchanged *)
Lemma leave_noout : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP nx have left ws rcu : Z)
                           (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 20 = zw left -> getr R 10 = zw have -> getr R 26 = zw rcu ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 12 <= FR \/ FR + 256 <= ZP) -> 0 <= ws <= left -> left < 2 ^ 31 ->
  0 <= rcu < 2 ^ 64 -> 0 <= have < 2 ^ 31 -> 0 <= nx < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 ->
  0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 -> 0 <= v18 < 2 ^ 64 -> 0 <= v19 < 2 ^ 64 -> 0 <= v20 < 2 ^ 64 ->
  0 <= v21 < 2 ^ 64 -> 0 <= v22 < 2 ^ 64 -> 0 <= v23 < 2 ^ 64 -> 0 <= v24 < 2 ^ 64 -> 0 <= v25 < 2 ^ 64 ->
  0 <= v26 < 2 ^ 64 -> 0 <= v27 < 2 ^ 64 ->
  cell s6u_segs M (S + 72) 4 ws -> cell s6u_segs M (FR + 144) 8 nx -> cell s6u_segs M (FR + 72) 8 ZP ->
  cell s6u_segs M (FR + 248) 8 v1 -> cell s6u_segs M (FR + 240) 8 v8 -> cell s6u_segs M (FR + 232) 8 v9 ->
  cell s6u_segs M (FR + 224) 8 v18 -> cell s6u_segs M (FR + 216) 8 v19 -> cell s6u_segs M (FR + 208) 8 v20 ->
  cell s6u_segs M (FR + 200) 8 v21 -> cell s6u_segs M (FR + 192) 8 v22 -> cell s6u_segs M (FR + 184) 8 v23 ->
  cell s6u_segs M (FR + 176) 8 v24 -> cell s6u_segs M (FR + 168) 8 v25 -> cell s6u_segs M (FR + 160) 8 v26 ->
  cell s6u_segs M (FR + 152) 8 v27 ->
  (forall x : word, ZP <= bv_unsigned x < ZP + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw pcb_leave) M s6u_rom)
                (mkst R' (zw v1) (wbytes (wbytes M (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have)) s6u_rom)
    /\ getr R' 10 = zw rcu /\ getr R' 2 = zw (FR + 256)
    /\ getr R' 1 = zw v1 /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9 /\ getr R' 18 = zw v18 /\ getr R' 19 = zw v19
    /\ getr R' 20 = zw v20 /\ getr R' 21 = zw v21 /\ getr R' 22 = zw v22 /\ getr R' 23 = zw v23 /\ getr R' 24 = zw v24
    /\ getr R' 25 = zw v25 /\ getr R' 26 = zw v26 /\ getr R' 27 = zw v27
    /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 12; 18; 20; 21; 22; 23; 26; 25; 27; 19; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP nx have left ws rcu v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 H2 H26 H19 H10 H23
    HFR HFRa HS HSa HZP HZPa HZF Hws Hl Hrc Hh Hnx Hra Hra2 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27
    Cws Cnx CZP C1 C8 C9 C18 C19 C20 C21 C22 C23 C24 C25 C26 C27 WZ.
  unfold pcb_leave. symex_pc_lit.
  symex s6u_segs ilt_C 40%nat [true]
    [RVal (EVar 53%nat); RVal (EVar 34%nat); RVal (EVar 33%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat);
     RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EVar 51%nat);
     RVal (EVar 52%nat)]
    [(2, EVar 32%nat); (19, EVar 54%nat); (20, EVar 55%nat); (10, EVar 36%nat); (26, EVar 38%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (36%nat, 2^31); (38%nat, 2^64); (40%nat, 2^64);
     (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64); (44%nat, 2^64); (45%nat, 2^64); (46%nat, 2^64); (47%nat, 2^64);
     (48%nat, 2^64); (49%nat, 2^64); (50%nat, 2^64); (51%nat, 2^64); (52%nat, 2^64); (53%nat, 2^31); (54%nat, 2^63);
     (55%nat, 2^31)]
    NoRegions [FR; ZP; nx; 0; have; 0; rcu; 0; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24; v25; v26; v27; ws; S; left]
    NoVals F0 F0' (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1168))) M s6u_rom) R' HR Hfr Hms.
  all: try tside.
  exists R'; split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (2%bv : reg) as A; rewrite A; reflexivity|].
  repeat (split; [lazymatch goal with |- getr _ ?k = _ => symex_reg HR (k : reg) as A; rewrite A; reflexivity end|]).
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
