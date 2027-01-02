(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 fb2fd1d76816ee5a9ed0b51361f56942 *)
(*         (          ,          ;        's fit word       ): ASan inflate_table's contract in the footprint form.
   J6A/Callee6ia.itable_run6a r3 word for word, with the run as `mstepsF s6a_segs RNG` (RNG the footprint AHEAPa
   already takes) and seven footprint facts after r3's premises: the image; the fake region (AFake_iface.afake_rng);
   the callees' stack window and its shadow; the state block and its shadow; the shadow of the four static tables
   lbase / lext / dbase / dext (the tables from AddrA.d_inflate_table__lbase on). Each shadow is stated in the layer's form,
   `rng RNG (shadow_of P) (Z.of_nat (nshz P L))` (the shape of J6BA/IfBkSpec6a.rng_sh RNG P L), so callers draw them
   from the same record facts as IfBkSpec6a's premises. The post is r3's. Proved by I6AF/Itab6aF.itable_run6aF_ok. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import Rod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import Callee6ia.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
                  list OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.

Definition itable_run6aF : Prop :=
  forall L RNG st LB (M : word -> option byte) (R : bvmap 5 word) (ty : codetype)
         (S lo codes nx bits pb usp : Z) (ra : word) (lens tbl work : arr),
    (* the call, as U's *)
    getr R 10 = zw (Callee6i.cty6 ty) -> getr R 11 = zw (S + 168 + 2 * lo) -> getr R 12 = zw codes ->
    getr R 13 = zw (S + 160) -> getr R 14 = zw pb -> getr R 15 = zw (S + 808) ->
    getr R 2 = zw usp -> getr R 1 = ra -> ret_ok ra ->
    (pb = S + 136 \/ pb = S + 140) ->
    0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> offimg_a S 7176 ->
    mapped M S 7176 -> rod6a_clear M ->
    (* the stack (FrameA's stack_malloc premises at the aligned sp), and tp for the runtime *)
    getr R 4 = zw RATP_A ->
    ATOP + 4096 + ITSTK_a <= usp -> usp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> usp mod 16 = 0 ->
    S + 7176 <= usp - ITSTK_a -> mapped M (usp - ITSTK_a) ITSTK_a ->
    (* ASan *)
    AHEAPa L RNG st LB M -> rt_cellsA M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M ->
    shz0 s6a_segs M S 7176 -> stk_shz0 s6a_segs M usp ITSTK_a -> stk_shw s6a_segs M usp ITSTK_a ->
    amem_rng S 7176 -> amem_rng (usp - ITSTK_a) ITSTK_a ->
    (* r3: the static tables lbase / lext / dbase / dext (AddrA's d_inflate_table names), as the main loop reads them *)
    shz s6a_segs M AddrA.d_inflate_table__lbase 62 -> shz s6a_segs M AddrA.d_inflate_table__lext 62 -> shz0 s6a_segs M AddrA.d_inflate_table__dbase 64 -> shz0 s6a_segs M AddrA.d_inflate_table__dext 64 ->
    (* r3: the live blocks and the fake region in the client windows; the state inside a live block, apart from the
       fake region *)
    (forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= S
               /\ S + 7176 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
    S + 7176 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= S ->
    (* the arrays, as U's *)
    arr_len lens = 320 -> arr_len tbl = 1444 -> arr_len work = 288 ->
    cells s6a_segs M (S + 168) 2 2 320 (arr_get lens) ->
    cells s6a_segs M (S + 1384) 4 4 1444 (arr_get tbl) ->
    cells s6a_segs M (S + 808) 2 2 288 (arr_get work) ->
    cell s6a_segs M (S + 160) 8 (S + 1384 + 4 * nx) -> cell s6a_segs M pb 4 bits ->
    (forall i, 0 <= i < 320 -> 0 <= arr_get lens i < 65536) ->
    (forall i, 0 <= i < 1444 -> 0 <= arr_get tbl i < 2 ^ 32) ->
    (forall i, 0 <= i < 288 -> 0 <= arr_get work i < 65536) ->
    0 <= lo -> lo + codes <= 320 -> 0 <= codes <= 288 ->
    (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 15) ->
    (ty = CODES -> codes <= 19 /\ bits = 7 /\ (forall s, 0 <= s < codes -> arr_get lens (lo + s) <= 7)) ->
    (ty = DISTS -> codes <= 32) ->
    1 <= bits <= 15 -> 0 <= nx -> nx + InftreesCoverage.it_room ty <= 1444 ->
    (* the footprint: the image, the fake region, the callees' stack window and its shadow, the state block and its
       shadow, the shadow of the four static tables (the tables from AddrA.d_inflate_table__lbase on) *)
    (*     (         ): the image range in the                     form (11-15: the decimal span literals) *)
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    rng RNG (usp - ITSTK_a) ITSTK_a ->
    rng RNG (shadow_of (usp - ITSTK_a)) (Z.of_nat (nshz (usp - ITSTK_a) ITSTK_a)) ->
    rng RNG S 7176 ->
    rng RNG (shadow_of S) (Z.of_nat (nshz S 7176)) ->
    rng RNG (shadow_of AddrA.d_inflate_table__lbase) (Z.of_nat (nshz AddrA.d_inflate_table__lbase 352)) ->
    let r := inflate_table ty lens lo codes tbl nx bits work in
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw A6a_ITABLE) M s6a_rom) (mkst R' ra M' s6a_rom)
      /\ getr R' 10 = zw (Callee6i.it_ret r) /\ (Callee6i.it_ret r = 0 \/ Callee6i.it_ret r = 1 \/ Callee6i.it_ret r = -1)
      /\ getr R' 2 = zw usp
      /\ (forall rg : reg, reg_in rg it_clob_a = false -> getr R' rg = getr R rg)
      /\ cells s6a_segs M' (S + 168) 2 2 320 (arr_get lens)
      /\ cells s6a_segs M' (S + 1384) 4 4 1444 (arr_get (Callee6i.it_tbl r))
      /\ cells s6a_segs M' (S + 808) 2 2 288 (arr_get (Callee6i.it_work r))
      /\ cell s6a_segs M' (S + 160) 8 (S + 1384 + 4 * Callee6i.it_table r) /\ cell s6a_segs M' pb 4 (Callee6i.it_bits r)
      /\ arr_len (Callee6i.it_tbl r) = 1444 /\ arr_len (Callee6i.it_work r) = 288
      /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (Callee6i.it_tbl r) i < 2 ^ 32)
      /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (Callee6i.it_work r) i < 65536)
      /\ (Callee6i.it_ret r = 0 -> 1 <= Callee6i.it_bits r <= 15 /\ nx + 2 <= Callee6i.it_table r <= nx + InftreesCoverage.it_room ty)
      /\ (forall x : word, M x <> None -> M' x <> None)
      (* the frame: the stack window and its shadow, the fake stack and its shadow, U's three state areas *)
      /\ agree_out (fake_out L ++ stk_out usp ITSTK_a ++ [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)]) M M'
      (* every live block of LB and the live fake frames' shadow are kept, outside the three state areas *)
      /\ fk_keep_out [(S + 808, 7144 - 792); (S + 160, 8); (pb, 4)] LB M M'
      (* ASan, kept *)
      /\ AHEAPa L RNG st LB M' /\ rt_cellsA M'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs M'
      /\ shz0 s6a_segs M' S 7176 /\ stk_shz0 s6a_segs M' usp ITSTK_a /\ stk_shw s6a_segs M' usp ITSTK_a
      /\ shz s6a_segs M' AddrA.d_inflate_table__lbase 62 /\ shz s6a_segs M' AddrA.d_inflate_table__lext 62 /\ shz0 s6a_segs M' AddrA.d_inflate_table__dbase 64
      /\ shz0 s6a_segs M' AddrA.d_inflate_table__dext 64.
End FXG.
