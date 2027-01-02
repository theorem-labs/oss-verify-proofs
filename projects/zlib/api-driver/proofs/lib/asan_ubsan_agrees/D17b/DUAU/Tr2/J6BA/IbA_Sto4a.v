(*                      (helper under                                , owner          ;            's assignment;     OK
                         by Envoy): D17b/DUAU/Tr2/J6BA/IbA_Sto4a.v, a FRESH AU RE-WALK of the Both J6BA/IbA_Sto4a, whose
   11-15 text is replay-REFUSED and was never opened. AU = the 11-15 Both code up to layout (         's
                                  ); the walks are read off           ibdis/dis/inflateBack.au.dis.
   SOURCES (each passed the five-pattern guard before it was read):
   - the statements: RECONSTRUCTED from the readable Both users IbA_Sto9a (its sto_m_copy / sto_m_back(0) calls, its BK
     assert, IbA_Sto8a.STOREGSM) and IbA_Sto10a (the sto_end2 call; ibmem_unput / IbMem6a.ibmem_f400 / ibmem_modest),
     the readable Both deps IbA_Sto2a, IbA_Sto3a, IbCtx6a (ib_fslots, pcb_disp), D6A ShadowE1.shz0_cell
     (                                              );
   - the engine kit and the strategy: the placed ASan twin                                                  (md5                                 ;
     strategy only, not its numbers).
   THE WALKS (AU, function-relative):
   - sto_m_copy, + 0x838 .. `jal __asan_memcpy` + 0x84c: a1 = next (a7 = NF + 32), s10 = the copy (zero-extended s4),
     a0 = put (s3), a2 = s10, ra = sto_MR;
   - sto_m_back / sto_m_back0, sto_MR + 0x850 .. + 0x8c8: a7 from frame 472; next + copy, its no-wrap and
     NULL-consistency checks, stored; s10 = put + copy with the same two checks, into a2; the length's shadow through s2
     (0); &length from frame 408, the length; have, left, length -= copy (s8, s5, s4); the length stored; s3 = a2;
     `bnez s4` to the head sto_C, else `j` sto_Z2;
   - sto_end2, sto_Z2 + 0xc58 .. + 0xc78, + 0x1cd0 .. `j` pcb_disp: put (a2) to frame 328, left (s5) to frame 376; the
     shadow of S + 8 (frame 384) checked 0; hold = bits = 0; the mode cell S + 8 (frame 392) := TYPE (frame 64). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*     , text-local *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rz := f_equal; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia.

(* AU (UBSan): the NULL-consistency check `snez x; seqz (x + c); xor; bnez` *)
Local Ltac null_ok :=
  lazymatch goal with
  | |- Z.lxor (if 0 <? ?D then 1 else 0) _ <> 0 =>
      destruct (Z.ltb_spec 0 D); [| lia];
      match goal with |- context [if ?e <? 1 then _ else _] => destruct (Z.ltb_spec e 1); [lia|] end;
      cbn; discriminate
  end.
Definition sto_Z2 : Z := (addr! (AddrAU.f_inflateBack + 0xc58)).   (* the end's SECOND entry (`sd a2,328(s1)`) *)
Definition icB2_C : cfg := CFG [] [] [] [sto_C; sto_Z2] [].
Definition icE2_C : cfg := CFG [] [] [] [pcb_disp] [].

(** the copy up to __asan_memcpy (AU + 0x838 .. `jal` + 0x84c, ra = sto_MR): a1 = next, s10 = the copy (zero-extended
    s4), a0 = put (s3), a2 = s10 *)
Lemma sto_m_copy : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (NF cp pp nx : Z),
  getr R 17 = zw (NF + 32) -> getr R 20 = zw cp -> getr R 19 = zw pp ->
  0 < NF < 2 ^ 47 -> 0 < cp < 2 ^ 31 -> 0 <= pp < 2 ^ 63 -> 0 <= nx < 2 ^ 63 ->
  cell s6a_segs M (NF + 32) 8 nx -> rng RNG (NF + 32) 8 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_M) M s6a_rom) (mkst R' (zw AddrAU.f___asan_memcpy) M s6a_rom)
    /\ getr R' 10 = zw pp /\ getr R' 11 = zw nx /\ getr R' 12 = zw cp /\ getr R' 1 = zw sto_MR
    /\ getr R' 26 = zw cp
    /\ (forall q, reg_in q [1; 10; 11; 12; 26]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF cp pp nx H17 H20 H19 HNF Hc Hpp Hnx Cnx Rn.
  unfold sto_M, sto_MR. symex_pc_lit.
  symexF_open s6a_segs icA_C 20%nat (@nil bool) [RVal (EVar 35%nat)]
    [(17, EVar 32%nat); (20, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2^48); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 2^63)]
    NoRegions [NF + 32; cp; pp; nx] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x838))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-MC" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-MC" T end; fail]|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | rz | match goal with |- ?G => idtac "G12" G end; fail]|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; first [reflexivity | rz | match goal with |- ?G => idtac "G26" G end; fail]|].
  fr_done Hfr.
Qed.

(** after __asan_memcpy (AU sto_MR + 0x850 .. + 0x8c8): next and put advanced (no wrap, NULL-consistent), next stored;
    the length cell's shadow (0); have, left, length -= copy; the length stored; the head sto_C, or `j` sto_Z2 *)
Section Back.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S NF len cp have left pp nx : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw ((S + 108) / 2 ^ 3 + SHB).
  Hypothesis H26 : getr R 26 = zw cp.
  Hypothesis H20 : getr R 20 = zw cp.
  Hypothesis H19 : getr R 19 = zw pp.
  Hypothesis H24 : getr R 24 = zw have.
  Hypothesis H21 : getr R 21 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 59.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hc : 0 < cp <= len.
  Hypothesis HL : len < 2 ^ 31.
  Hypothesis Hcl : cp <= left < 2 ^ 31.
  Hypothesis Hch : cp <= have < 2 ^ 31.
  Hypothesis Hpp : 0 < pp /\ pp + cp < 2 ^ 63.
  Hypothesis Hnx : 0 < nx /\ nx + cp < 2 ^ 63.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis DNF : NF + 40 <= FA \/ FA + 504 <= NF + 32.
  Hypothesis DNS : NF + 40 <= S \/ S + 7176 <= NF + 32.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C472 : cell s6a_segs M (FA + 472) 8 (NF + 32).
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 nx.
  Hypothesis C408 : cell s6a_segs M (FA + 408) 8 (S + 108).
  Hypothesis Clen : cell s6a_segs M (S + 108) 4 len.
  Hypothesis WN : forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 504.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis Rn : rng RNG (NF + 32) 8.

  Local Ltac pre :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 S 7176 (S + 108) AmS AmS ltac:(lia)) as A92;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 NF 64 (S + 108) AmS AmN ltac:(lia)) as N92;
    pose proof (shadow_of_range (S + 108) ltac:(lia)) as R92; rewrite shadow_of_div in R92; unfold SHB in R92, H18;
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma sto_m_back : len - cp <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw sto_MR) M s6a_rom)
                  (mkst R' (zw sto_C)
                        (wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + cp))) (zw (S + 108))
                                (Z_to_le_bytes 4 (len - cp))) s6a_rom)
      /\ getr R' 19 = zw (pp + cp) /\ getr R' 24 = zw (have - cp) /\ getr R' 21 = zw (left - cp)
      /\ getr R' 20 = zw (len - cp) /\ getr R' 12 = zw (pp + cp) /\ getr R' 17 = zw (NF + 32) /\ getr R' 28 = zw 2
      /\ (forall q, reg_in q [10; 11; 12; 17; 19; 20; 21; 24; 26; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H26 H20 H19 H24 H21 HFA HS HSa HNF Hc HL Hcl Hch Hpp Hnx DS DNF DNS AmS AmN ZS
              C472 Cnx C408 Clen WN W92 Rf Rs Rsh Rn.
    intros Hz. pre. rewrite shadow_of_div in N92, A92. unfold sto_MR, sto_C. symex_pc_lit.
    symexF_open s6a_segs icB2_C 40%nat [true; true; true; true; false; true]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (26, EVar 34%nat); (20, EVar 34%nat); (19, EVar 35%nat);
       (24, EVar 36%nat); (21, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^31);
       (38%nat, 2^31); (39%nat, 2^48); (40%nat, 2^63); (41%nat, 2^60); (42%nat, 2^31)]
      NoRegions [FA; (S + 108) / 2 ^ 3 + 2147450880; cp; pp; have; left; 0; NF + 32; nx; S + 108; len]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x850))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try null_ok.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-MB" G end.
    exists R'. split; [symex_pc_lit; rewrite ?szwrap32_small in Hms by lia; first [exact Hms | match type of Hms with ?T => idtac "HMS-MB" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

  Lemma sto_m_back0 : len - cp = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw sto_MR) M s6a_rom)
                  (mkst R' (zw sto_Z2)
                        (wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (nx + cp))) (zw (S + 108))
                                (Z_to_le_bytes 4 (len - cp))) s6a_rom)
      /\ getr R' 19 = zw (pp + cp) /\ getr R' 24 = zw (have - cp) /\ getr R' 21 = zw (left - cp)
      /\ getr R' 20 = zw (len - cp) /\ getr R' 12 = zw (pp + cp) /\ getr R' 17 = zw (NF + 32) /\ getr R' 28 = zw 2
      /\ (forall q, reg_in q [10; 11; 12; 17; 19; 20; 21; 24; 26; 28]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H26 H20 H19 H24 H21 HFA HS HSa HNF Hc HL Hcl Hch Hpp Hnx DS DNF DNS AmS AmN ZS
              C472 Cnx C408 Clen WN W92 Rf Rs Rsh Rn.
    intros Hz. pre. rewrite shadow_of_div in N92, A92. unfold sto_MR, sto_Z2. symex_pc_lit.
    symexF_open s6a_segs icB2_C 40%nat [true; true; true; true; false; false]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (26, EVar 34%nat); (20, EVar 34%nat); (19, EVar 35%nat);
       (24, EVar 36%nat); (21, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^31);
       (38%nat, 2^31); (39%nat, 2^48); (40%nat, 2^63); (41%nat, 2^60); (42%nat, 2^31)]
      NoRegions [FA; (S + 108) / 2 ^ 3 + 2147450880; cp; pp; have; left; 0; NF + 32; nx; S + 108; len]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x850))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try null_ok.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-MB0" G end.
    exists R'. split; [symex_pc_lit; rewrite ?szwrap32_small in Hms by lia; first [exact Hms | match type of Hms with ?T => idtac "HMS-MB0" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (17%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
    split; [symex_reg HR (28%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

End Back.

(** the end from its second entry (AU sto_Z2 + 0xc58 .. + 0xc78, + 0x1cd0 .. `j` pcb_disp) *)
Lemma sto_end2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S pp left : Z),
  getr R 9 = zw FA -> getr R 12 = zw pp -> getr R 21 = zw left ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 -> 0 <= pp < 2 ^ 63 -> 0 <= left < 2 ^ 63 ->
  (S + 7176 <= FA \/ FA + 504 <= S) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504 ->
  cell s6a_segs M (FA + 384) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 392) 8 (S + 8) -> cell s6a_segs M (FA + 64) 8 TYPE ->
  (forall x : word, FA + 328 <= bv_unsigned x < FA + 336 -> M x <> None) ->
  (forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  rng RNG FA 504 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_Z2) M s6a_rom)
     (mkst R' (zw pcb_disp)
        (wbytes (wbytes (wbytes M (zw (FA + 328)) (Z_to_le_bytes 8 pp)) (zw (FA + 376)) (Z_to_le_bytes 8 left))
                (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) s6a_rom)
     /\ getr R' 25 = zw 0 /\ getr R' 21 = zw 0
     /\ (forall q, reg_in q [10; 11; 21; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S pp left H9 H12 H21 HFA HS HSa Hpp Hl DS AmS AmF C384 Zsh C392 C64 W328 W376 W8 Rf Rs Rsh.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. rewrite shadow_of_div in R8.
  rewrite shadow_of_div in C384, Zsh.
  assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  (* the shadow byte of S + 8 lies apart from the frame (its two stores): za1 left this separation open *)
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or S 7176 FA 504 (S + 8) AmS AmF ltac:(lia)) as F8. rewrite shadow_of_div in F8.
  assert (Rty : 0 <= TYPE < 2 ^ 31) by (unfold TYPE; lia).
  unfold sto_Z2, pcb_disp. symex_pc_lit.
  symexF_open s6a_segs icE2_C 30%nat [true]
    [RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(9, EVar 32%nat); (12, EVar 33%nat); (21, EVar 34%nat)]
    [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^31)]
    NoRegions [FA; pp; left; (S + 8) / 2 ^ 3 + 2147450880; S + 8; TYPE] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xc58))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-E2" G end.
  exists R'. split; [symex_pc_lit; rewrite ?Z.mod_small in Hms by (unfold TYPE; lia); first [exact Hms | match type of Hms with ?T => idtac "HMS-E2" T end; fail]|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  fr_done Hfr.
Qed.
End FXG.
