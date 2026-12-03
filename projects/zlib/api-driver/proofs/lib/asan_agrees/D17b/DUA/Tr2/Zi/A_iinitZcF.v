(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_iinitZcF.v (       , md5                                 ) by               (no change) +             ; bundle claim                 Walked code inflateInit2_ (zcalloc / zcfree defaults): the same instructions in r2 and 11-15 up to relocation (objdump: the shadow-base .got load and the pc-relative adds to zcalloc / zcfree; zcfree identical, zcalloc tail-jumps to the renamed tramp_malloc). Decimals kept: 17 x ShadowA.SHB.     pre-split: the 13 saves after carve_frame one zstep per sentence. *)
(*         (ZC on ASan, ITEM 4 piece 1;           item 2): the inflate init entry at zlib's own hooks, the zc twin of
   pc-inflate's dsl entry. uncompress2 leaves zalloc = zfree = opaque = 0, so the entry takes both install branches:
   zalloc := zcalloc and opaque := 0, zfree := zcfree, each store behind its shadow check, then joins the dsl path and
   calls strm->zalloc = zcalloc. Back from the call the dsl pieces apply as they are (generic in zah / zfh / opq).
   zlib 1.4 (                 , STATEMENT EDIT; the 1.4 ASan image,                                 ): at 1.4
   inflateInit_ ([a1115]) is a four instruction jump to inflateInit2_ (A_iinitStmt.aiiA_jump), so the entry with the
   install branches is inflateInit2_'s ([a1115] .. [a1115]): [ai2Z_enter], the zc twin of A_i2Stmt.ai2A_enter, takes
   the place of 1.3.1's [aiiZ_enter] (which was inflateInit_'s own inlined entry; that code is gone).
   - the frame, geometry and footprint are A_i2Stmt's (112 bytes, 13 saves, 8 unwritten bytes jk);
   - the two installed pointers are pc-relative at 1.4 (`auipc ; add`, [a1115] zcalloc = [a1115], [a1115] zcfree =
     [a1115]): the two .got premises of 1.3.1 (a_inflateInit__2 / _3 in ro_cells form) are gone;
   - windowBits w rides in a1 and ends in s11, as on the dsl path;
   - the call's ra is A_i2Stmt.A_I2_RA_ZA (inflateInit2_ + 0x13c).
   Back from zcalloc: A_i2Stmt.ai2A_za0 / ai2A_zaS at zah = zcalloc, zfh = zcfree, opq = 0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.   (* sxb_small *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitStmt A_i2Stmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_iinitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.

Section Stmts.
Context {rc : runConstT}.

(** [ai2Z_enter]: inflateInit2_'s prologue, the checks, msg := NULL, zalloc := zcalloc, opaque := 0, zfree := zcfree:
    at zcalloc's entry with a0 = 0 (opaque), a1 = 1, a2 = 7176, ra = A_I2_RA_ZA; the other registers as
    A_i2Stmt.ai2A_enter leaves them (s0 = pv + 80, s1 = pv + 72, s3 = pv, s4 = pv + 64, s6 = SHB, s7 / s8 / s10 the
    shadow of s1 / s0 / s4, s11 = windowBits) *)
Definition ai2Z_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (VER vk msg st opq w : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 48) (aii_strm msg st 0 0 opq) -> shz0 psegs m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    (* the version string: '1' at VER, its shadow byte vk allows a 1-byte read, both in the footprint *)
    AddrA.img_lo <= VER < AddrA.img_hi -> bytes_at psegs m VER [Z_to_bv 8 49] ->
    u8ro psegs m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (jk : list byte) (a4 a5 a6 : word),
       munch [(sp - 112, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rt_cellsA m' -> stk psegs m' lo (sp - 112) ->
       ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 48) (aii_strm 0 st AddrA.f_zcalloc AddrA.f_zcfree 0) -> shz0 psegs m' pv 112 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_I2_RA_ZA) (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 II_STATE_SIZE) (Z_to_bv 64 AddrA.f_zcalloc) a4 a5 a6 x17
                  x18 (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 64)) x21 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 (shadow_of (pv + 80))) x25 (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 w) x28 x29 x30 x31)
             F (Z_to_bv 64 AddrA.f_zcalloc) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 VER) (Z_to_bv 64 112)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_I2) fc None m (seg_rom psegs)).

Lemma ai2Z_enter_ok : ai2Z_enter.
Proof.
  unfold ai2Z_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st opq w
    x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZO VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_I2, A_I2_RA_ZA, II_STATE_SIZE, ai2A_frame, aii_strm in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH |- *. unfold SHB in SZP, RPVS, RVS, VSH, SHV |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 4352)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 4352)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  (* PROLOGUE: the frame, the 13 saves, li a4,-6 ; beqz a2 *)
  pose proof (munch_refl [(sp - 112, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. carve_frame 112%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. brF_f K0. clear K0.
  (* auipc ; ld GOT ; ld s6 = SHB ; srl a5,a2,3 ; add a5,a5,s6 ; lb a5 = shadow(VER) *)
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegs mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegs mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegs mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegs mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
  (* bnez a5: vk = 0 falls through; otherwise the slow path (and a6,a2,7 ; blt a6,a5) comes back *)
  destruct VOK as [V0|(V1 & V2)].
  1: (subst vk; zstep; if_false).
  2: (zstep; brF_t K0; clear K0; zstep; zstep;
      replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8;
      brF_t_by K0 ltac:(rewrite !A_iinitF.signed_small64 in K0 by lia; lia); clear K0).
  (* both: li a5,112 ; bne a3,a5 ; lbu a2 = '1' ; li a3,49 ; bne ; beqz a0 *)
  all: (zstep; zstep; if_false; zstep; zstep; zstep; if_false; zstep; brF_f K1; clear K1).
  (* add a2,a0,48 ; srl ; add ; lbu shadow(pv + 48) ; bnez ; sd zero -> msg *)
  all: (zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_false; zstep).
  (* add s4,a0,64 ; srl s10 ; add s10 ; lbu shadow(pv + 64) ; bnez ; ld zalloc = 0 ; add s0,a0,80 ; bnez a2 (falls) *)
  all: (zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 64) 8; sh_rd SZP 8; zstep; zstep; if_false;
        zstep; zstep; zstep; brF_f K2; clear K2).
  (* lbu a2,0(s10) ; bnez ; auipc ; add a2 = zcalloc ; sd -> zalloc *)
  all: (zstep; zstep; if_false; zstep; zstep; zstep).
  (* srl a2,s0,3 ; add ; lbu shadow(pv + 80) ; bnez ; sd zero -> opaque *)
  all: (zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false; zstep).
  (* add s1,a0,72 ; srl s7 ; add s7 ; lbu shadow(pv + 72) ; bnez ; ld zfree = 0 ; bnez a2 (falls) *)
  all: (zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 72) 9; sh_rd SZP 9; zstep; zstep; if_false;
        zstep; zstep; brF_f K3; clear K3).
  (* lbu a2,0(s7) ; bnez ; auipc ; add a2 = zcfree ; sd -> zfree *)
  all: (zstep; zstep; if_false; zstep; zstep; zstep).
  (* the join: lbu a2,0(s10) (read afresh: the stores moved the memory) ; bnez ; mv s11,a1 ; srl s8,s0,3 ; add s8 ;
     lbu shadow(pv + 80) ; bnez *)
  all: (sh_rd SZP 8; zstep; zstep; if_false; zstep;
        zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false).
  (* mv s3,a0 ; ld a3 = zalloc ; ld a0 = opaque ; lui ; addw a2 = 7176 ; li a1,1 ; jalr a3 *)
  all: (zstep; zstep; zstep; zstep; zstep; zstep; zstep; rewrite ?ret_pc_even by lia).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZP1 := fresh "SZP1" in let RT1 := fresh "RT1" in
         assert (SZP1 : shz0 psegs mm pv 112)
           by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
         assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA mm)
           by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia);
         replace (SVP + 8) with (Z.shiftr (pv + 64) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]
       end.
Qed.

End Stmts.
