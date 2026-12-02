(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1DiA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): DICT, part 2: the walks (               ).
   zlib 1.4 (                     , re-derived from the 1.4 image, inflate at a30d4): DICT's code at +0xed4 reads
   state->havedict (S + 24, frame 104) behind its shadow check, moves left (t4) to s6 and loads s7 := &strm->adler
   (frame 344); it stores nothing to frame 496 (next stays in s10):
   - idc_nd (havedict = 0): +0x4a58, RESTORE (next_out := put, avail_out := s6, next_in := s10, avail_in := s11,
     state->hold, state->bits; each store behind its shadow check, the chain lf_mem1), then the 1.4 step
     strm->total_in += zext32 (in - have) (in = frame 336, behind total_in's shadow check), s7 := 2 (Z_NEED_DICT),
     a0 := frame 416, to the return (+0x4e88);
   - idc_hd (havedict <> 0): a0 = a1 = a2 = 0, `jal adler32` (ra = +0xf10);
   - idc_after: adler32's return: check := a0 (frame 392), strm->adler := a0 (s7), a0 / ra / t5 / t3 / t6 / t2
     reloaded (frames 416 / 408 / 448 / 456 / 464 / 480), t4 := s6, mode := TYPE (frame 472 - 18), into TYPE's code
     (+0xf7c).
   1.3.1 (              ): DICT's code stored next to frame 496 first, reloaded s5 from it after the call, kept no
   total_in step; the registers had been renamed by role, which put ra and left in the wrong registers here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA1.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (           ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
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
Local Ltac sh1 := match goal with |- context [?y / 2 ^ 3 + 2147450880 + 1] =>
                    replace (y / 2 ^ 3 + 2147450880 + 1) with (y / 2 ^ 3 + 2147450881) by lia end; sh_sep.

Definition idc_A : Z := (addr! (AddrA.f_inflate + 0xed4)).
Definition idc_RA : Z := (addr! (AddrA.f_inflate + 0xf10)).
Definition idcR_C : cfg := CFG [] [] [] [pca_ret] [].
Definition idcT_C : cfg := CFG [] [] [] [ity_A] [].

(** havedict = 0: RESTORE, strm->total_in += in - have (zlib 1.4), return Z_NEED_DICT *)
Section ND.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S FK PUT left nx have hold bits tin inn : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Htin : 0 <= tin < 2 ^ 64.
  Hypothesis Hin : 0 <= inn < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C96 : cell s6a_segs M (FA + 104) 8 (S + 24).
  Hypothesis C20 : cell s6a_segs M (S + 24) 4 0.
  Hypothesis C360 : cell s6a_segs M (FA + 344) 8 (ZP + 96).
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24)).
  Hypothesis C280 : cell s6a_segs M (FA + 272) 8 (ZP + 24).
  Hypothesis C448 : cell s6a_segs M (FA + 424) 8 PUT.
  Hypothesis C312 : cell s6a_segs M (FA + 304) 8 (shadow_of (ZP + 32)).
  Hypothesis C336 : cell s6a_segs M (FA + 328) 8 (shadow_of ZP).
  Hypothesis C320 : cell s6a_segs M (FA + 312) 8 (shadow_of (ZP + 8)).
  Hypothesis C288 : cell s6a_segs M (FA + 280) 8 (ZP + 8).
  Hypothesis C328 : cell s6a_segs M (FA + 320) 8 (shadow_of (S + 96)).
  Hypothesis C272 : cell s6a_segs M (FA + 264) 8 (S + 96).
  Hypothesis C384 : cell s6a_segs M (FA + 368) 8 (shadow_of (S + 104)).
  Hypothesis C392 : cell s6a_segs M (FA + 376) 8 (S + 104).
  Hypothesis CZ16 : cell s6a_segs M (ZP + 16) 8 tin.
  Hypothesis Cin : cell s6a_segs M (FA + 336) 8 inn.
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 640.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 24) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh24;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 32) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh32;
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh0;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh8;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 16) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh16;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh80;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88;
    pose proof (shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (shadow_of_range (ZP + 32) ltac:(lia)) as R32; pose proof (shadow_of_range ZP ltac:(lia)) as R0;
    pose proof (shadow_of_range (ZP + 8) ltac:(lia)) as R8; pose proof (shadow_of_range (S + 96) ltac:(lia)) as R80;
    pose proof (shadow_of_range (ZP + 16) ltac:(lia)) as R16;
    pose proof (shadow_of_range (S + 104) ltac:(lia)) as R88;
    pose proof (ia_shadow_of_range (S + 24) ltac:(lia)) as R20; rewrite shadow_of_div in R20;
    unfold SHB in R24, R32, R0, R8, R80, R88, R16, R20, H25;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(lia)) as A32Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(lia)) as A0Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(lia)) as A8Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 16) AmZ AmZ ltac:(lia)) as A16Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 16) AmZ AmS ltac:(lia)) as A16S;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(lia)) as A80Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(lia)) as A88Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(lia)) as A88S;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 640 (ZP + 24) AmZ AmF ltac:(lia)) as K24;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 640 (ZP + 32) AmZ AmF ltac:(lia)) as K32;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 640 ZP AmZ AmF ltac:(lia)) as K0;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 640 (ZP + 8) AmZ AmF ltac:(lia)) as K8;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 640 (ZP + 16) AmZ AmF ltac:(lia)) as K16;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 640 (S + 96) AmS AmF ltac:(lia)) as K80;
    pose proof (LayoutA.shadow_apart_or S 7176 FA 640 (S + 104) AmS AmF ltac:(lia)) as K88;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide DZF; hide DSF; hide DZS; hide A32Z; hide A0Z; hide A8Z; hide A16Z; hide A16S; hide A80Z; hide A88Z;
    hide A88S; hide K24; hide K32; hide K0; hide K8; hide K16; hide K80; hide K88;
    unfold lf_mem1, idc_A, pca_ret.

  (* zlib 1.4: nine branches (the ninth: total_in's shadow check, taken); the frame cells that hold &next_out
     (ZP + 24) and &avail_in (ZP + 8) are read as ZP's variable plus a literal (             S6's form for the Both
     image): total_in's read at 16(s2) falls in the hull of the stores through s2, and the executor wants every
     other base's stores apart from that hull. EVar 53 = total_in, EVar 54 = in. *)
  Lemma idc_nd :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idc_A) M s6a_rom)
                  (mkst R' (zw pca_ret)
                        (wbytes (lf_mem1 M ZP S nx have PUT left hold bits) (zw (ZP + 16))
                                (Z_to_le_bytes 8 (tin + (inn - have) mod 2 ^ 32)))
                        s6a_rom)
      /\ getr R' 23 = zw 2 /\ getr R' 10 = zw FK
      /\ (forall q, reg_in q [10; 11; 12; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof using All.
    pre.
    symexF_open s6a_segs idcR_C 100%nat [true; false; true; false; true; false; true; false; true]
      [RVal (EVar 39%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0);
       RVal (EAdd (EVar 33%nat) (ELit 24)); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0);
       RVal (EVar 45%nat); RVal (ELit 0);
       RVal (EVar 46%nat); RVal (ELit 0); RVal (EAdd (EVar 33%nat) (ELit 8)); RVal (EVar 48%nat); RVal (ELit 0);
       RVal (EVar 49%nat);
       RVal (EVar 50%nat); RVal (ELit 0); RVal (EVar 51%nat);
       RVal (ELit 0); RVal (EVar 53%nat); RVal (EVar 54%nat); RVal (EVar 52%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (29, EVar 34%nat); (26, EVar 35%nat); (27, EVar 36%nat);
       (20, EVar 37%nat); (19, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^64); (38%nat, 64);
       (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^63); (44%nat, 2^60);
       (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60); (49%nat, 2^60); (50%nat, 2^60);
       (51%nat, 2^60); (52%nat, 2^63); (53%nat, 2^64); (54%nat, 2^31)]
      NoRegions [FA; ZP; left; nx; have; hold; bits; S + 24; ZP + 96; shadow_of (ZP + 24); ZP + 24; PUT;
                 shadow_of (ZP + 32); shadow_of ZP; shadow_of (ZP + 8); ZP + 8; shadow_of (S + 96); S + 96;
                 shadow_of (S + 104); S + 104; FK; tin; inn]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xed4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 37: try symexF_acc. 36: try symexF_acc. 35: try symexF_acc. 34: try symexF_acc. 33: try symexF_acc. 32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc. 28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc. 23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try sh1. 13: try side. 11: try side. 10: try side. 9: try side. 8: try side. 7: try side. 6: try side. 5: try side. 4: try side. 3: try side. 2: try side. 1: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: try (lazymatch goal with |- _ \/ _ => unfold lhd in *; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDCND" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IDCND" T end; fail]|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End ND.

(** havedict <> 0: the call adler32(0, Z_NULL, 0) *)
Section HD.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S left : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C96 : cell s6a_segs M (FA + 104) 8 (S + 24).
  Hypothesis C20 : cell s6a_segs M (S + 24) 4 1.
  Hypothesis C360 : cell s6a_segs M (FA + 344) 8 (ZP + 96).
  Hypothesis Rf : rng RNG FA 640.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (* zlib 1.4: s6 := left (t4), s7 := &strm->adler; the call sets ra; no store *)
  Lemma idc_hd :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idc_A) M s6a_rom) (mkst R' (zw ihd_ADL) M s6a_rom)
      /\ getr R' 1 = zw idc_RA /\ getr R' 10 = zw 0 /\ getr R' 11 = zw 0 /\ getr R' 12 = zw 0
      /\ getr R' 22 = zw left /\ getr R' 23 = zw (ZP + 96)
      /\ (forall q, reg_in q [1; 10; 11; 12; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof using All.
    unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 24) ltac:(lia)) as R20; rewrite shadow_of_div in R20; unfold SHB in R20.
    unfold idc_A, ihd_ADL, idc_RA.
    symexF s6a_segs ihdADL_C 40%nat [true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 1); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (29, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^48); (35%nat, 2^48)]
      NoRegions [FA; left; S + 24; ZP + 96] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xed4))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try sh1. 1: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDCHD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IDCHD" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End HD.

(** adler32's return (a0 = 1): check := 1, strm->adler := 1, the reloads, mode := TYPE, TYPE's code *)
Section After.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FK left : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw 1.
  Hypothesis H27 : getr R 23 = zw (ZP + 96).
  Hypothesis H6 : getr R 22 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C448 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis WS : forall y : word, S + 8 <= bv_unsigned y < S + 48 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 96 <= bv_unsigned y < ZP + 104 -> M y <> None.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  (* zlib 1.4: the reloads are a0, ra, t5, t3, t6, t2 (frames 416 / 408 / 448 / 456 / 464 / 480); t4 := s6; next
     stays in s10 (callee-saved across adler32), so no frame 496 read *)
  Lemma idc_after :
    exists R', mstepsF s6a_segs RNG (mkst R (zw idc_RA) M s6a_rom)
      (mkst R' (zw ity_A)
         (wbytes (wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 1)) (zw (ZP + 96)) (Z_to_le_bytes 8 1))
                 (zw (S + 8)) (Z_to_le_bytes 4 16191)) s6a_rom)
      /\ getr R' 1 = zw (S + 8) /\ getr R' 10 = zw FK /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ getr R' 31 = zw (S + 108) /\ getr R' 28 = zw (S + 28) /\ getr R' 29 = zw left /\ getr R' 7 = zw (S + 56)
      /\ (forall q, reg_in q [1; 7; 10; 11; 12; 13; 28; 29; 30; 31]%bv = false -> getr R' q = getr R q).
  Proof using All.
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ'.
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32.
    pose proof (ia_shadow_of_range (ZP + 96) ltac:(lia)) as R96.
    rewrite shadow_of_div in R8, R32, R96; unfold SHB in R8, R32, R96.
    unfold idc_RA, ity_A.
    symexF_open s6a_segs idcT_C 60%nat [true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat);
       RVal (EAdd (EVar 41%nat) (ELit 2147450880)); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, ELit 1); (23, EVar 33%nat); (22, EVar 40%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^63); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^31); (41%nat, 2^57)]
      NoRegions [FA; ZP + 96; S + 40; FK; S + 8; S + 28; S + 108; S + 56; left; (S + 8) / 2 ^ 3] NoVals
      F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0xf10))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try sh1. 2: try side. 1: try side. all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDCAF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IDCAF" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End After.
End FXG.
